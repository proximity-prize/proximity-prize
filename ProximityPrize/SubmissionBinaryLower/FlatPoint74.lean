import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
private abbrev _qb {α:Type} := @Lean.RArray.branch α
private abbrev _ql {α:Type} := @Lean.RArray.leaf α
private abbrev _qa := Int.Internal.Linear.Expr.add
private abbrev _qs := Int.Internal.Linear.Expr.sub
private abbrev _qn := Int.Internal.Linear.Expr.neg
private abbrev _qm := Int.Internal.Linear.Expr.mulL
private abbrev _qk := Int.Internal.Linear.Expr.num
private abbrev _qv := Int.Internal.Linear.Expr.var
private abbrev _qc (q:ℤ) (i:Nat) : Int.Internal.Linear.Expr := .mulL q (.var i)
private abbrev _qd (i:Nat) : Int.Internal.Linear.Expr := .neg (.var i)
private abbrev _qo := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.alt
private abbrev _qp := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.both
private abbrev _qg (e:Int.Internal.Linear.Expr) : ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .le (.num 0) e
private abbrev _qh (e:Int.Internal.Linear.Expr) : Lean.RArray ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .leaf (.le (.num 0) e)
private abbrev _qle := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.le
private abbrev _qlt := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.lt
private abbrev _q0:=_qv 0
private abbrev _q1:=_qv 1
private abbrev _q2:=_qv 2
private abbrev _q3:=_qv 3
private abbrev _q4:=_qv 4
private abbrev _q5:=_qv 5
private abbrev _q6:=_qv 6
private abbrev _q7:=_qv 7
private abbrev _q8:=_qv 8
private abbrev _q9:=_qv 9
private abbrev _q10:=_qv 10
private abbrev _q11:=_qv 11
private abbrev _q12:=_qv 12
private abbrev _q13:=_qv 13
private abbrev _q14:=_qv 14
private abbrev _q15:=_qv 15
private abbrev _q16:=_qv 16
private abbrev _q17:=_qv 17
private abbrev _q18:=_qv 18
private abbrev _q19:=_qv 19
private abbrev _q20:=_qv 20
private abbrev _q21:=_qv 21
private abbrev _q22:=_qv 22
private abbrev _q23:=_qv 23
private abbrev _q24:=_qv 24
private abbrev _q25:=_qv 25
private abbrev _q26:=_qv 26
private abbrev _q27:=_qv 27
private abbrev _r0:=_qd 0
private abbrev _r1:=_qd 1
private abbrev _r2:=_qd 2
private abbrev _r3:=_qd 3
private abbrev _r4:=_qd 4
private abbrev _r5:=_qd 5
private abbrev _r6:=_qd 6
private abbrev _r7:=_qd 7
private abbrev _r8:=_qd 8
private abbrev _r9:=_qd 9
private abbrev _r10:=_qd 10
private abbrev _r11:=_qd 11
private abbrev _r12:=_qd 12
private abbrev _r13:=_qd 13
private abbrev _r14:=_qd 14
private abbrev _r15:=_qd 15
private abbrev _r16:=_qd 16
private abbrev _r17:=_qd 17
private abbrev _r18:=_qd 18
private abbrev _r19:=_qd 19
private abbrev _r20:=_qd 20
private abbrev _r21:=_qd 21
private abbrev _r22:=_qd 22
private abbrev _r23:=_qd 23
private abbrev _r24:=_qd 24
private abbrev _r25:=_qd 25
private abbrev _r26:=_qd 26
private abbrev _f0:=(_ql (_qo (_qg _r13) (_qg (_qa (_qn (_qk 1)) _q13))))
private abbrev _f1:=(_ql (_qo (_qg _r15) (_qg (_qa (_qn (_qk 1)) _q15))))
private abbrev _f2:=(_ql (_qo (_qg (_qa (_qn (_qk 1)) _r0)) (_qg _q0)))
private abbrev _f3:=(_ql (_qo (_qg _r3) (_qg (_qa (_qn (_qk 1)) _q3))))
private abbrev _f4:=(_ql (_qo (_qg _r21) (_qg (_qa (_qn (_qk 1)) _q21))))
private abbrev _f5:=(_ql (_qo (_qg _r6) (_qg (_qa (_qn (_qk 1)) _q6))))
private abbrev _f6:=(_qh (_qa (_qa (_qa (_qa (_qc 2 8) _r9) (_qc 3 0)) _r1) (_qc (-4) 2)))
private abbrev _f7:=(_ql (_qo (_qg _r14) (_qg (_qa (_qn (_qk 1)) _q14))))
private abbrev _f8:=(_ql (_qo (_qg _r18) (_qg (_qa (_qn (_qk 1)) _q18))))
private abbrev _f9:=(_ql (_qo (_qg _r20) (_qg (_qa (_qn (_qk 1)) _q20))))
private abbrev _fa:=(_qh (_qa (_qa (_qa (_qk 1) _r11) _q12) (_qc 2 13)))
private abbrev _fb:=(_ql (_qo (_qg _r2) (_qg (_qa (_qn (_qk 1)) _q2))))
private abbrev _fc:=(_ql (_qo (_qg _r4) (_qg (_qa (_qn (_qk 1)) _q4))))
private abbrev _fd:=(_qh (_qa (_qa (_qk 1) _r0) _r2))
private abbrev _fe:=(_qh (_qa (_qa (_qa (_qk 1) _r2) (_qc 2 3)) _q7))
private abbrev _ff:=(_qh (_qa (_qk 1) _r3))
private abbrev _fg:=(_qh (_qa _q0 _r1))
open ucl
variable {i b v k r e w g a z u n D d χ : ℤ}
namespace F74A0
open ugQ
private def tbl : Lean.RArray Formula := (_qb 30 (_qb 15 (_qb 7 (_qb 3 (_qb 1 (_qh _q14) (_qb 2 (_qh (_qa _r9 _q14)) (_qh _q9))) (_qb 5 (_qb 4 (_qh _q18) (_qh (_qa (_qa (_qk 1) _r14) _r18))) (_qb 6 (_qh _q12) (_qh (_qa (_qk 1) _r12))))) (_qb 11 (_qb 9 (_qb 8 (_qh (_qa (_qa (_qc (-2) 4) _r12) _q16)) (_qh _q4)) (_qb 10 (_qh _q16) (_qh (_qa _q14 _q15)))) (_qb 13 (_qb 12 (_qh (_qa (_qa (_qa (_qa _r9 (_qc 3 14)) (_qc 2 15)) (_qc (-4) 18)) _r19)) (_qh _q8)) (_qb 14 (_qh _q22) (_qh (_qa (_qc (-32) 2) _q13)))))) (_qb 22 (_qb 18 (_qb 16 (_qh (_qa (_qc 32 2) _r13)) (_qb 17 (_qh (_qa (_qc (-32) 7) _q22)) (_qh (_qa (_qc 32 7) _r22)))) (_qb 20 (_qb 19 (_qh (_qa (_qa _q2 (_qc (-2) 3)) _r7)) _fe) (_qb 21 (_qh (_qa (_qa (_qa (_qa _q15 _r16) _r17) _q19) _q22)) (_qh (_qa (_qa (_qa (_qa _r15 _q16) _q17) _r19) _r22))))) (_qb 26 (_qb 24 (_qb 23 (_qh (_qa (_qa (_qc (-8) 6) _q12) _q17)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 6)) _r12) _r17))) (_qb 25 (_qh (_qa (_qa (_qa _q1 (_qc (-8) 6)) (_qc 2 12)) _q17)) (_qh (_qa (_qa (_qa (_qa (_qk 2) _q1) (_qc 8 6)) (_qc (-2) 12)) _r17)))) (_qb 28 (_qb 27 (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 6)) (_qc (-4458) 7)) _q11) (_qc 200 12)) (_qc 200 17))) (_qh _q20)) (_qb 29 (_qh (_qa (_qa _q14 _q16) (_qc (-2) 20))) (_qh (_qa (_qk 1) _r21))))))) (_qb 45 (_qb 37 (_qb 33 (_qb 31 (_qh (_qa (_qc 2 0) _r10)) (_qb 32 (_qh (_qa (_qc (-2) 0) _q10)) (_qh (_qa (_qa (_qk 1) _q10) _q20)))) (_qb 35 (_qb 34 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r8 _q10) _q12) _r13) _q16) _q19) (_qc (-4) 20)) _q21) _r22)) (_qg (_qa (_qa (_qa _r1 _q10) _q13) _r17)))) (_qh _q5)) (_qb 36 (_qh _r13) (_qh _q13)))) (_qb 41 (_qb 39 (_qb 38 (_qh (_qa (_qa _q14 _q16) _r19)) (_qh (_qa (_qa _q14 _q15) _q19))) (_qb 40 (_ql (_qo (_qg _r18) (_qp (_qg (_qa (_qn (_qk 2)) _q16)) (_qg _r19)))) (_ql (_qo (_qg _r19) (_qo (_qg (_qa (_qn (_qk 1)) _q14)) (_qg (_qa (_qn (_qk 2)) _q8))))))) (_qb 43 (_qb 42 (_ql (_qo (_qg _r12) (_qg (_qa _r14 _r18)))) (_qh (_qa (_qa (_qa (_qc (-1600) 6) _q11) (_qc 200 12)) (_qc 200 17)))) (_qb 44 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) _r1) (_qc (-88) 5)) (_qc 13 9)) (_qc (-78) 10)) _r11) (_qc 85 12)) (_qc 101 13)) (_qc (-389) 14)) (_qc (-201) 15)) (_qc (-86) 16)) (_qc 573 18)) (_qc 68 19))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r6)) (_qg _q6))))))) (_qb 52 (_qb 48 (_qb 46 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r1)) (_qg _q1))) (_qb 47 _f7 _f1)) (_qb 50 (_qb 49 _f8 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r19)) (_qg (_qa (_qk 1) _q19))))) (_qb 51 (_ql (_qo (_qg (_qa (_qk 7) _r16)) (_qg (_qa (_qn (_qk 8)) _q16)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 5) _q0) _r10) _r14) _r16)) (_qg (_qa (_qa (_qa (_qa (_qn (_qk 6)) _r0) _q10) _q14) _q16))))))) (_qb 56 (_qb 54 (_qb 53 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r3)) (_qg _q3))) (_ql (_qo (_qg (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-2) 14)) _r15) (_qc 2 18))) (_qg (_qa (_qa (_qc 2 14) _q15) (_qc (-2) 18)))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk 4) _r20)) (_qg (_qa (_qn (_qk 5)) _q20)))) _f2)) (_qb 58 (_qb 57 (_ql (_qo (_qg _r12) (_qg (_qa (_qn (_qk 1)) _q12)))) (_ql (_qo (_qg (_qa (_qk 2) _r19)) (_qg (_qa (_qn (_qk 3)) _q19))))) (_qb 59 (_ql (_qo (_qg (_qa (_qk 1) _r15)) (_qg (_qa (_qn (_qk 2)) _q15)))) _f5))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x800c442a04301876182e3c744c72045a18328013543a38501c200826341e4028402a003c406600665040300a40643c4c385c1010300e2c345842401238163c14480880004042404a4c4a442c506c4c2a801e801d4428801c801b801a2018801980184038800538084c4c307048064c50801704321444801680024c6248604c4f80153852284280140c688012241680118010800f2840800e800d404e2050800b800a80098008800180033c282c548007344818582404800634463c5e3052300c3c6a8004484e3800581a 0x1c00c04b00000900ca228431030b2b0d4037a83f00000000100ca843000000000a228431000000000a22845b000000001c00c853000000001202bc1700000c14cc17ac55000000000808c00f000000002427bc5f000000000c2cac3500000207ce13d8210a87601bd41ed04100000900ca22845b000000001c00c80900000900ca228433000000001202cc170000001bd41ed04100000c14cc2cc42f000000002015d03900000d11d62aa841000000000a228433000000002a1dd037000002074e12d823000000001a23ac55000000001a238c69000000000037a83f000000000c2cc42f000000000c17ac550000000012019445
  (pS 44 (pC 20838 11 0x245c40a61110d954166711e6f26e4b50431b06529954abc282e5645614a41b04d16b1262c5785d805d59fd6185404605806a0c7313997448a105e1750174545ea23a21a6295785c4b34d900a8886caa0b3388f376d89b82903c74754854c2221a12a57859171b317eda0110d694ef1f92cce23cde6dc96a086360ca52129578505cac8ac29483609a2d624958af0bb17448a105e1757c880b00c818e6273017567f587e5eaf85a245e1720174545ea23a21a4a95785c405970884544434252af0b800ef1811511a48be1a12a4d785bd4ae5a) (pC 22374 13 0x348745471d5654baad7bee5292570ceb61d351027263d1d26d40ada92d2d5790e13a0d2552d1df32dc24d27358ad87854409c98f4749b656d496962bc8709d148d255911d454aa9495433ad87c209ee95644750a05a12562b61f41a4aa5a3be652d6a4675b0f8413dd2a968ea19684956ad87d14806aaa5aab5ee26727dc256ab61f74203eb0a8bad482896d49cd62bc29a4f2e4d217d51a9a59558cebc2b02e30b4915daf217d5180d631f005a561af0b68d228de556bd4d8d74d4f460bc2b02e30b4b75e349f5445824f0b649a4e6b0675e17818f45ab0211f6f4906da4e249cb4bd5e6313a0d25288b0516a48be5013160cebc281f48b8afd45d6a41448098b15e17b0356307d011945053152bfb0e2783ca689461683a92c5d0ede905013152bc2d020db5445828b12039a9e1aaf1368d27972690857dbd34b3ab19d785bc014ec60a291920f60a732ac6d7ce1fc3a1a39bc8f69b428bc2f401a8e64c286727c2b70c5a1af1789e4358c603580ce4c8b8f1a569bac7f2fdf23afe6da794d128c2d03575146e1533c24f5b95ad5785a1bb56221a087619aa848e20a12c4ef1b963f83cdd02b62eb29f500119272b56afec389d22d367160c0119e13a3d04497a916e761407f5f30e673b138413dd22d36715832920df8284b9b5ebb7f13a2f00d60c19c9111c4142569bac7f2f93b8d214c4bc5614cc9187dca7212ea03faf9c05f8719c37425e2886821d866ca123882ceb53bc6e58fe0f374507526eb8506501ad4abc29aba8a370c99e127adcad6abc2ee34b745828b52ca5399d58cebc2e104f74ea4dd16ab2d09cceb55e1741abab2d7ae0af13294385dd7a8528538b5103420bc2ea))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= 1+(-e) := by clear * - eu;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (-32)*(g/32)+g := by clear * - gd;omega
 have f15 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f16 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f17 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f18 : 0 <= (g/32)+(-2)*(((g-z)/32)/2)+(-(z/32)) := by clear * - gd zd;omega
 have f19 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f20 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f21 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f22 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f23 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f24 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f25 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f26 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f27 : 0 <= xx := by clear * - xn;omega
 have f28 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f29 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f30 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f31 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f32 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f33 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f34 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f35 : 0 <= (-g) := by clear * - g0;omega
 have f36 : 0 <= g := by clear * - g0;omega
 have f37 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f38 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f39 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f40 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f41 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f42 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f43 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f44 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f46 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f47 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f48 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f49 : (0 <= (-2)+(-w) \/ 0 <= 1+w) := by clear * - ii;omega
 have f50 : (0 <= 7+(-r) \/ 0 <= (-8)+r) := by clear * - ii;omega
 have f51 : (0 <= 5+(χ/2)+(-χ)+(-i)+(-r) \/ 0 <= (-6)+(-(χ/2))+χ+i+r) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-(((g-z)/32)/2)) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v \/ 0 <= (2)*i+k+(-2)*v) := by clear * - ii;omega
 have f54 : (0 <= 4+(-xx) \/ 0 <= (-5)+xx) := by clear * - ii;omega
 have f55 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f56 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f57 : (0 <= 2+(-w) \/ 0 <= (-3)+w) := by clear * - ii;omega
 have f58 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ii;omega
 have f59 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf (uhd i v r w g)) (.branch 7 (.leaf ((e+u)/8)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
end F74A0
namespace F74A1
open ugQ
private def tbl : Lean.RArray Formula := (_qb 29 (_qb 14 (_qb 7 (_qb 3 (_qb 1 (_qh _q13) (_qb 2 (_qh _q8) (_qh _q17))) (_qb 5 (_qb 4 (_qh (_qa (_qa (_qk 1) _r13) _r17)) (_qh _q11)) (_qb 6 (_qh (_qa (_qk 1) _r11)) (_qh (_qa (_qa (_qc 2 4) _q11) _r15))))) (_qb 10 (_qb 8 (_qh (_qa (_qa (_qc (-2) 4) _r11) _q15)) (_qb 9 (_qh _q4) (_qh _q15))) (_qb 12 (_qb 11 (_qh (_qa _q13 _q14)) (_qh (_qa (_qa (_qa (_qa _r8 (_qc 3 13)) (_qc 2 14)) (_qc (-4) 17)) _r18))) (_qb 13 (_qh _q7) (_qh _q21))))) (_qb 21 (_qb 17 (_qb 15 (_qh (_qa (_qc 32 2) _r12)) (_qb 16 (_qh (_qa (_qc (-32) 6) _q21)) (_qh (_qa (_qc 32 6) _r21)))) (_qb 19 (_qb 18 (_qh (_qa (_qa (_qa (_qk 1) _r2) (_qc 2 3)) _q6)) (_qh (_qa (_qa (_qa (_qa _q14 _r15) _r16) _q18) _q21))) (_qb 20 (_qh (_qa (_qa (_qa (_qa _r14 _q15) _q16) _r18) _r21)) (_qh (_qa (_qk 1) _q1))))) (_qb 25 (_qb 23 (_qb 22 (_qh (_qa (_qa (_qc (-8) 5) _q11) _q16)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 5)) _r11) _r16))) (_qb 24 (_qh (_qa (_qa (_qa _q1 (_qc (-8) 5)) (_qc 2 11)) _q16)) (_qh (_qa (_qa (_qa (_qa (_qk 2) _q1) (_qc 8 5)) (_qc (-2) 11)) _r16)))) (_qb 27 (_qb 26 (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 5)) (_qc (-4458) 6)) _q10) (_qc 200 11)) (_qc 200 16))) (_qh _q19)) (_qb 28 (_qh (_qa (_qa _q13 _q15) (_qc (-2) 19))) (_qh (_qa (_qk 1) _r20))))))) (_qb 44 (_qb 36 (_qb 32 (_qb 30 (_qh (_qa (_qc 2 0) _r9)) (_qb 31 (_qh (_qa (_qc (-2) 0) _q9)) (_qh (_qa (_qa (_qk 1) _q9) _q19)))) (_qb 34 (_qb 33 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r7 _q9) _q11) _r12) _q15) _q18) (_qc (-4) 19)) _q20) _r21)) (_qg (_qa (_qa (_qa _r1 _q9) _q12) _r16)))) (_qh _r12)) (_qb 35 (_qh _q12) (_qh (_qa (_qa _q13 _q15) _r18))))) (_qb 40 (_qb 38 (_qb 37 (_qh (_qa (_qa _q13 _q14) _q18)) (_ql (_qo (_qg _r17) (_qp (_qg (_qa (_qn (_qk 2)) _q15)) (_qg _r18))))) (_qb 39 (_qh (_qa (_qa (_qa (_qc (-1600) 5) _q10) (_qc 200 11)) (_qc 200 16))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-141) 1)) (_qc (-141) 9)) _r10) (_qc 520 11)) (_qc 241 12)) (_qc (-948) 13)) (_qc (-341) 14)) (_qc (-661) 15)) (_qc 1211 17)) (_qc 325 18)) (_qc 129 21))))) (_qb 42 (_qb 41 _f4 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r5)) (_qg _q5)))) (_qb 43 _f2 (_ql (_qo (_qg (_qa (_qk 1) _r15)) (_qg (_qa (_qn (_qk 2)) _q15)))))))) (_qb 51 (_qb 47 (_qb 45 (_ql (_qo (_qg _r11) (_qg (_qa (_qn (_qk 1)) _q11)))) (_qb 46 (_ql (_qo (_qg _r19) (_qg (_qa (_qn (_qk 1)) _q19)))) (_ql (_qo (_qg _r5) (_qg (_qa (_qn (_qk 1)) _q5)))))) (_qb 49 (_qb 48 _f8 _f0) (_qb 50 _f5 (_ql (_qo (_qg (_qa (_qk 3) _r5)) (_qg (_qa (_qn (_qk 4)) _q5))))))) (_qb 55 (_qb 53 (_qb 52 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r3)) (_qg (_qa (_qk 1) _q3)))) (_ql (_qo (_qg (_qa (_qk 15) _r0)) (_qg (_qa (_qn (_qk 16)) _q0))))) (_qb 54 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-2) 13)) _r14) (_qc 2 17)) _q18)) (_qg (_qa (_qa (_qa (_qc 2 13) _q14) (_qc (-2) 17)) _r18)))) (_ql (_qo (_qg (_qa (_qk 29) _r9)) (_qg (_qa (_qn (_qk 30)) _q9)))))) (_qb 57 (_qb 56 (_ql (_qo (_qg (_qa (_qk 14) _r0)) (_qg (_qa (_qn (_qk 15)) _q0)))) (_ql (_qo (_qg (_qa (_qk 4) _r5)) (_qg (_qa (_qn (_qk 5)) _q5))))) (_qb 58 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r14)) (_qg _q14))) _fc))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x8002800880058009381440260440541e3c122c083c264c5a0c223c0e800c387210102c0e284e800a246c0c6618223c40440480033436484630401430243c346a006e3446402438485420081c283280073414485e00544c3e3406042e5038244010743c460068484880123044402a145c801134003824801014708001800f800e3c4a2c2c541a386a5424800d186254263c5634605450800b142c1c18243a145214642002402c80062c58284c80040430444a80002c0a3042 0x12131a00c407000000002225ac59000000001e13b043000006084633a8330509a70652208431030c7507e81ccc35000000001a00c40700000d006423c44b000000000c108c6700001507e81ccc35000000002423c44b00000706522084310509a015521e8431000000000e0ca441000000000808bc0f00000a13402aa43d00000000002aa43d00000000281ccc35000000001001b817
  (pC 22374 15 0x4d1ea4038c0b6fc88b1648393c5b2d7f44b44da368a2400607132b143ba48be22c6a7c26fecb5f1a6b17214222a0638a94a91e4df6be133f8523854567625355524219805b0aee58d4f85159d894d52490d283105a7c2de2533e876c2ec49060a4f85a5881ba9a175a43a601ab2daa1a339fc2cae56263585a41b333aa1198337054f732ae2f19cfec05727139a3585a5d6908980643ccfecab2daa20b39fd805f2713900e65d057722a11c6b081666353f1227afd8c9c6e8159d06c05140ec64bca93e1713ed0d09413c480b6d04169fef11e4af4da5600385d0cfe16a5a95d2c68243488818e294fbed7c26e64572ff723d0895c33a86652f84c4372d2005e99fd95916ace761d76c52dbf241d39018a833b0e5a26d1b45e8d93d225f1941b1498a257874fe1c8ee6e4c02b3aba251552d4504149d87c5ea4128c8b444104a41c989b80aeb0ba815d59173449e621c19d87a8649234f6f4da43a03565b5438674ab2fc989190d012100bc6284f850d0111eaa9074e406b22b59cf85b1a0ca09e94989d3fc995cbffe4f6348e11e1a936d2524908e83751cbc2c6dcdc4819d9c489412299eaa908e9c80d6458339f0a327a52af1927cc12031527c29c9bc5f65af7a5c1dbd225d91cbc2eb8a5f9bbc0aece27970ddad11ec29c8684e0ac8ab75cac1cc7aaa8a6a880ce7c28c86ac8ab75c941f34f641242d2785e1bb06c0da921a105e17556759e4c92d241d3965d72f4d5d407f7294cf0fa2b1bd8f36c6859d999d510c4a0127a56458339f0b9a3584d41941b1498a53f5c7e5e272028a88861714a055d2d2005e82033b0e4aeb0ba815d591734494b8621e9d87a80a1a02400bd04067c28289402a2aa8a08253e1535464a0920882094189f124b139ae51906b93e13450bc2e005894d5249294188293e16f5c05728051418c9794a7c2d8ac4aeb0ba81c5c1172f4c4f310f0d5dc3e4d494fb434c14bc92baa0a5ffc631ba348f078d13d4f214be5f8d238ab4a840)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= e := by clear * - en;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f15 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f16 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f17 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f18 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f19 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f20 : 0 <= 1+D := by clear * - lo;omega
 have f21 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f22 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f23 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f24 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f25 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f26 : 0 <= xx := by clear * - xn;omega
 have f27 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f28 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f29 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f30 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f31 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f32 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f33 : 0 <= (-g) := by clear * - g0;omega
 have f34 : 0 <= g := by clear * - g0;omega
 have f35 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f36 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f37 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f38 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f39 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f40 : (0 <= (-z) \/ 0 <= (-1)+z) := by clear * - ii;omega
 have f41 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f43 : (0 <= 1+(-r) \/ 0 <= (-2)+r) := by clear * - ii;omega
 have f44 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f45 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f46 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f48 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f49 : (0 <= (-(z/32)) \/ 0 <= (-1)+(z/32)) := by clear * - ii;omega
 have f50 : (0 <= 3+(-((e+u)/8)) \/ 0 <= (-4)+((e+u)/8)) := by clear * - ii;omega
 have f51 : (0 <= (-2)+(-(((g-z)/32)/2)) \/ 0 <= 1+(((g-z)/32)/2)) := by clear * - ii;omega
 have f52 : (0 <= 15+(-(χ/2)) \/ 0 <= (-16)+(χ/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v+w \/ 0 <= (2)*i+k+(-2)*v+(-w)) := by clear * - ii;omega
 have f54 : (0 <= 29+(-χ) \/ 0 <= (-30)+χ) := by clear * - ii;omega
 have f55 : (0 <= 14+(-(χ/2)) \/ 0 <= (-15)+(χ/2)) := by clear * - ii;omega
 have f56 : (0 <= 4+(-((e+u)/8)) \/ 0 <= (-5)+((e+u)/8)) := by clear * - ii;omega
 have f57 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f58 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (z/32)) (.leaf a))) (.branch 9 (.leaf b) (.branch 10 (.leaf χ) (.leaf d))))) (.branch 16 (.branch 13 (.branch 12 (.leaf e) (.leaf g)) (.branch 14 (.leaf i) (.branch 15 (.leaf k) (.leaf r)))) (.branch 19 (.branch 17 (.leaf u) (.branch 18 (.leaf v) (.leaf w))) (.branch 20 (.leaf xx) (.branch 21 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
end F74A1
namespace F74T0
open ugQ
private def tbl : Lean.RArray Formula := (_qb 27 (_qb 13 (_qb 6 (_qb 3 (_qb 1 (_qh _q15) (_qb 2 (_qh (_qa _r10 _q15)) (_qh _q10))) (_qb 4 (_qh _q20) (_qb 5 (_qh (_qa (_qa (_qk 1) _r15) _r20)) (_qh (_qa (_qk 1) _r13))))) (_qb 9 (_qb 7 (_qh (_qa (_qa (_qc 2 6) _q13) _r18)) (_qb 8 (_qh (_qa (_qa (_qc (-2) 6) _r13) _q18)) (_qh _q6))) (_qb 11 (_qb 10 (_qh (_qa _q15 _q16)) (_qh (_qa (_qa (_qa (_qa _r10 (_qc 3 15)) (_qc 2 16)) (_qc (-4) 20)) _r21))) (_qb 12 (_qh _q9) (_qh _q23))))) (_qb 20 (_qb 16 (_qb 14 (_qh (_qa (_qc 32 2) _r14)) (_qb 15 (_qh (_qa (_qc 32 8) _r23)) (_qh (_qa (_qa (_qa (_qk 1) _r2) (_qc 2 3)) _q8)))) (_qb 18 (_qb 17 (_qh (_qa (_qa (_qa (_qa _q16 _r18) _r19) _q21) _q23)) (_qh (_qa (_qa (_qa (_qa _r16 _q18) _q19) _r21) _r23))) (_qb 19 (_qh (_qa (_qa _q15 _q18) (_qc (-2) 22))) (_qh (_qa (_qc 2 0) _r11))))) (_qb 23 (_qb 21 (_qh (_qa (_qc (-2) 0) _q11)) (_qb 22 (_qh (_qa (_qa (_qk 1) _q11) _q22)) (_qh _q7))) (_qb 25 (_qb 24 (_qh (_qa (_qn (_qk 32)) _q14)) (_qh (_qa (_qn (_qk 1)) _q2))) (_qb 26 (_qh _r23) (_qh (_qa _q13 _r15))))))) (_qb 41 (_qb 34 (_qb 30 (_qb 28 (_qh (_qa _q13 _r20)) (_qb 29 (_qh (_qa (_qa (_qa (_qa _q7 (_qc (-2) 15)) (_qc (-2) 18)) (_qc 4 20)) _q21)) (_ql (_qo (_qg (_qa (_qa (_qa (_qa _r9 (_qc (-2) 14)) _q17) _q18) _q21)) (_qg (_qa (_qa (_qa (_qc (-2) 14) _q15) (_qc 2 17)) _q18)))))) (_qb 32 (_qb 31 (_qh (_qa (_qa (_qa _q1 _r14) _q15) _q18)) (_ql (_qo (_qg _r20) (_qg (_qa (_qn (_qk 2)) _q18))))) (_qb 33 (_qh _r19) (_qh _q19)))) (_qb 37 (_qb 35 (_qh (_qa (_qa (_qc (-8) 4) _q13) _q17)) (_qb 36 (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 4)) _r13) _r17)) (_qh (_qa _q4 (_qc (-2) 5))))) (_qb 39 (_qb 38 (_qh (_qa (_qa (_qk 1) _r4) (_qc 2 5))) (_qh (_qa (_qa (_qk 1) _q1) _r17))) (_qb 40 (_qh (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 5)) (_qc (-4458) 8)) _q12) (_qc 200 13))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) _r1) (_qc (-88) 7)) (_qc 13 10)) (_qc (-78) 11)) _r12) (_qc 85 13)) (_qc 101 14)) (_qc (-389) 15)) (_qc (-201) 16)) (_qc (-86) 18)) (_qc 573 20)) (_qc 68 21))))))) (_qb 48 (_qb 44 (_qb 42 (_ql (_qo (_qg (_qa (_qk 5) _r4)) (_qg (_qa (_qn (_qk 6)) _q4)))) (_qb 43 (_ql (_qo (_qg _r7) (_qg (_qa (_qn (_qk 1)) _q7)))) _f2)) (_qb 46 (_qb 45 (_ql (_qo (_qg (_qa (_qk 1) _r5)) (_qg (_qa (_qn (_qk 2)) _q5)))) _f3) (_qb 47 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r16)) (_qg _q16))) _f1))) (_qb 51 (_qb 49 _f0 (_qb 50 _f4 _f5)) (_qb 53 (_qb 52 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r11)) (_qg (_qa (_qk 2) _q11)))) (_ql (_qo (_qg (_qa (_qk 1) _r21)) (_qg (_qa (_qn (_qk 2)) _q21))))) (_qb 54 (_ql (_qo (_qg (_qa (_qk 2) _r16)) (_qg (_qa (_qn (_qk 3)) _q16)))) _f9))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x406a506c482448202802405c80051c2c00562c263c245438343418100830044c5468480e3c088004401254141052483a40221c381046081a34608002104a582a4822144a800c1864800b383a0c5a043c34361c54800a2c668009402080088007503e382e5462304e5c3280064446280480033c005824340a201c4c425c18800180004c401458 0x5164824c44500000d02cc08c80f00000307d827ac2b00000a00ce1c844d000000000e1c843d00000c13c02bac29000000002e0cd03f000000000e1c844d000000000c08c80f000000001e00d009000000001827ac2b000000001402c0150403a316c40fb81b
  (pC 20838 12 0x8a28d7b0357318514c556b635f33a3da0aefe25112281324b8f60402ab2868f19bbee6effc15c7c4a00682c94972093c3a32c19d18501c5c981b1456179138aa593d85411590298aea0ffe1d1988ce8c2ec42cd1be23d8591880f0e88b467472815d1c4e0d5c1d4d89a2b05c822a4f0cb4674617368450452051c02b69a0c5d21b17ace8e5017d1c4d8e00d14527b0a822a4f0e8cb467461783a9a034560b904549e1968ce8c2e6e50a40a38056d800a8558ba4233059d185b18a4ff71e8da2e4b5a11cc8d071c1ab115748445db3a394033a389d49e6cea72e3835600c43494b5e33a30a8010911cb4d9e572003445833a30bc010952cbe8ac8800db91168ce8c2e20952cbec8d7439001a4a5ac99d1e9e57331382d6a4f367555ec0d5cc61453155252d88ce8c2a0e5f7f80ad6a8f0920156e445a33a30a8a9a54d09150988e07845b1027e19d1e502ba3e6dee503ea81997db5aa1ec91585b96ab68452051c02bdde68324486c5cb3a3880aed7280be8e36c6a4f36753971c1ab00621b5a5af19d185d0a46496524ab47e00d2d65b8574674626d68a40a387b5c15b496744d3668ac2d8454d2a684d092ce89a6d332ad0c1f135aa527c8a08c92cb005497e2ef73185164486362b3a3d413d6c4ba)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= i+k := by clear * - ki;omega
 have f10 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f11 : 0 <= a := by clear * - an;omega
 have f12 : 0 <= z := by clear * - zn;omega
 have f13 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f14 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f15 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f16 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f17 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f18 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f19 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f20 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f21 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f22 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f23 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f24 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f25 : 0 <= (-z) := by clear * - zz;omega
 have f26 : 0 <= e+(-i) := by clear * - ge no;omega
 have f27 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f28 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f29 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f30 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f31 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f32 : 0 <= (-u) := by clear * - un;omega
 have f33 : 0 <= u := by clear * - un;omega
 have f34 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f35 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f36 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f37 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f38 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f39 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f40 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f41 : (0 <= 5+(-((n+e)/8)) \/ 0 <= (-6)+((n+e)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-(uhd i v r w g)) \/ 0 <= (-1)+(uhd i v r w g)) := by clear * - ii;omega
 have f43 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f44 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f45 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f49 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f50 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f51 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f52 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ii;omega
 have f53 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ii;omega
 have f54 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2))))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf (uhd i v r w g)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf n)))) (.branch 21 (.branch 19 (.leaf r) (.branch 20 (.leaf u) (.leaf v))) (.branch 22 (.leaf w) (.branch 23 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
end F74T0
namespace F74T1
open ugQ
private def tbl : Lean.RArray Formula := (_qb 24 (_qb 12 (_qb 6 (_qb 3 (_qb 1 (_qh _q14) (_qb 2 (_qh _q9) (_qh _q19))) (_qb 4 (_qh (_qa (_qa (_qk 1) _r14) _r19)) (_qb 5 (_qh (_qa (_qk 1) _r12)) (_qh (_qa (_qa (_qc 2 6) _q12) _r17))))) (_qb 9 (_qb 7 (_qh (_qa (_qa (_qc (-2) 6) _r12) _q17)) (_qb 8 (_qh (_qa _r12 _q17)) (_qh (_qa (_qa (_qa (_qa _r9 (_qc 3 14)) (_qc 2 15)) (_qc (-4) 19)) _r20)))) (_qb 10 (_qh _q8) (_qb 11 (_qh _q22) (_qh (_qa (_qc 32 2) _r13)))))) (_qb 18 (_qb 15 (_qb 13 (_qh (_qa (_qc (-32) 7) _q22)) (_qb 14 (_qh (_qa (_qc 32 7) _r22)) _fe)) (_qb 16 (_qh (_qa (_qa (_qa (_qa _q15 _r17) _r18) _q20) _q22)) (_qb 17 (_qh (_qa (_qa (_qa (_qa _r15 _q17) _q18) _r20) _r22)) (_qh (_qa (_qa _q14 _q17) (_qc (-2) 21)))))) (_qb 21 (_qb 19 (_qh (_qa (_qc 2 0) _r10)) (_qb 20 (_qh (_qa (_qc (-2) 0) _q10)) (_qh (_qa (_qa (_qk 1) _q10) _q21)))) (_qb 22 (_qh (_qa (_qn (_qk 32)) _q13)) (_qb 23 (_qh _r22) (_qh (_qa _q12 _r14))))))) (_qb 36 (_qb 30 (_qb 27 (_qb 25 (_qh (_qa _q12 _r19)) (_qb 26 (_ql (_qo (_qg (_qa (_qa (_qa (_qa _r8 (_qc (-2) 13)) _q16) _q17) _q20)) (_qg (_qa (_qa (_qa (_qc (-2) 13) _q14) (_qc 2 16)) _q17)))) (_qh (_qa (_qa (_qa _q1 _r13) _q14) _q17)))) (_qb 28 (_ql (_qo (_qg _r19) (_qg (_qa (_qn (_qk 2)) _q17)))) (_qb 29 (_qh _r18) (_qh _q18)))) (_qb 33 (_qb 31 (_qh (_qa (_qa (_qc (-8) 4) _q12) _q16)) (_qb 32 (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 4)) _r12) _r16)) (_qh (_qa _q4 (_qc (-2) 5))))) (_qb 34 (_qh (_qa (_qa (_qk 1) _r4) (_qc 2 5))) (_qb 35 (_qh (_qa (_qa (_qk 1) _q1) _r16)) (_qh (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 5)) (_qc (-4458) 7)) _q11) (_qc 200 12))))))) (_qb 42 (_qb 39 (_qb 37 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-141) 1)) (_qc (-141) 10)) _r11) (_qc 520 12)) (_qc 241 13)) (_qc (-948) 14)) (_qc (-341) 15)) (_qc (-661) 17)) (_qc 1211 19)) (_qc 325 20)) (_qc 129 22))) (_qb 38 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r15)) (_qg _q15))) (_ql (_qo (_qg (_qa (_qk 1) _r5)) (_qg (_qa (_qn (_qk 2)) _q5)))))) (_qb 40 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r10)) (_qg (_qa (_qk 2) _q10)))) (_qb 41 _f5 _f3))) (_qb 45 (_qb 43 (_ql (_qo (_qg (_qa (_qk 31) _r16)) (_qg (_qa (_qn (_qk 32)) _q16)))) (_qb 44 _f7 _f4)) (_qb 46 _f9 (_qb 47 (_ql (_qo (_qg _r12) (_qg (_qa (_qn (_qk 1)) _q12)))) _f2))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x4c30185080021c18305c005e440a40545020542844324c04483a302e8001440c3856505a54584c364422582c38063c203810103e1442081c341604343c4a342a8007144c284e34328006800580048003240238000c522c465814440e54221c1a3008800048380444 0x1804985100000000261bc839000005134821c03f00000900de08d82100000706c40b8c1d000000001201bc1100000000040b8c1d000000001623a829
  (pC 20838 14 0x71a34512a34850141492ca00a080ce4f3817d0c49c9a34512a348509241e0f7819108ec0141219c9e702fa189a40ad34987c47ba370071003767275d4672b13384c63f0d445974ac100b59c9c302fafd752f958d9916f868962d0f06a8d35c01c40140bd9c9d7519cac4bbc6618d8b54028292591065e3393a413c12e3313542156d4171819108e84901119c985454d3d0d22c5724b08835d4c536c91185394549415d7d63cff4448847424833019c98549f3eb29a4488474260f2a4f8cbd67261515e5497194c2deb96ac56706bab888b99ea10ab6a0a02554833059c985a94a802b4f856c5a7b6439b8038801db393e151bcac4cef1aacf045974ac100b59c9d752f95899872c2ba6ab2c15a1fec9118594d9c2330c6c5aa11413e0cf41492aa9011c03f93b103394e06786b2)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-e)+r := by clear * - er rn en eu;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f13 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f14 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f16 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f17 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f18 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f19 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f20 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f21 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f22 : 0 <= (-z) := by clear * - zz;omega
 have f23 : 0 <= e+(-i) := by clear * - ge no;omega
 have f24 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f25 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f26 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f27 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f28 : 0 <= (-u) := by clear * - un;omega
 have f29 : 0 <= u := by clear * - un;omega
 have f30 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f31 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f32 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f33 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f34 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f35 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f36 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f37 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f38 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f39 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f40 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f41 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f42 : (0 <= 31+(-n) \/ 0 <= (-32)+n) := by clear * - ii;omega
 have f43 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f44 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f45 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f46 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f47 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((n+e)/8))))) (.branch 8 (.branch 6 (.leaf (((n+e)/8)/2)) (.branch 7 (.leaf ((r-e)/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf n)))) (.branch 20 (.branch 18 (.leaf r) (.branch 19 (.leaf u) (.leaf v))) (.branch 21 (.leaf w) (.branch 22 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
end F74T1
namespace F74L0
open ugQ
private def tbl : Lean.RArray Formula := (_qb 28 (_qb 14 (_qb 7 (_qb 3 (_qb 1 (_qh _q15) (_qb 2 (_qh (_qa _r10 _q15)) (_qh _q10))) (_qb 5 (_qb 4 (_qh _q19) (_qh (_qa (_qa (_qk 1) _r15) _r19))) (_qb 6 (_qh (_qa (_qk 1) _r13)) (_qh (_qa (_qa (_qc 2 4) _q13) _r17))))) (_qb 10 (_qb 8 (_qh (_qa (_qa (_qc (-2) 4) _r13) _q17)) (_qb 9 (_qh (_qa (_qa (_qa (_qa _r10 (_qc 3 15)) (_qc 2 16)) (_qc (-4) 19)) _r20)) (_qh _q9))) (_qb 12 (_qb 11 (_qh _q23) (_qh (_qa (_qc 32 2) _r14))) (_qb 13 (_qh (_qa (_qc 32 8) _r23)) (_qh (_qa (_qa (_qa (_qk 1) _r2) (_qc 2 3)) _q8)))))) (_qb 21 (_qb 17 (_qb 15 (_qh (_qa (_qa (_qa (_qa _q16 _r17) _r18) _q20) _q23)) (_qb 16 (_qh (_qa (_qa (_qa (_qa _r16 _q17) _q18) _r20) _r23)) (_qh (_qa (_qk 1) _q1)))) (_qb 19 (_qb 18 (_qh (_qa (_qa (_qc (-8) 6) _q13) _q18)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 6)) _r13) _r18))) (_qb 20 (_qh (_qa (_qa (_qa (_qa (_qk 2) _q1) (_qc 8 6)) (_qc (-2) 13)) _r18)) (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 6)) (_qc (-4458) 8)) _q12) (_qc 200 13)) (_qc 200 18)))))) (_qb 24 (_qb 22 (_qh (_qa (_qa _q15 _q17) (_qc (-2) 21))) (_qb 23 (_qh _q22) (_qh (_qa (_qk 1) _r22)))) (_qb 26 (_qb 25 (_qh (_qa (_qc 2 0) _r11)) (_qh (_qa (_qc (-2) 0) _q11))) (_qb 27 (_qh (_qa (_qa (_qk 1) _q11) _q21)) (_qh (_qa (_qc (-2) 7) _q21))))))) (_qb 42 (_qb 35 (_qb 31 (_qb 29 (_ql (_qo (_qg _r21) (_qo (_qg (_qa _r14 _q21)) (_qo (_qg (_qa (_qc 2 7) _r21)) (_qg (_qa (_qa (_qn (_qk 1)) _r11) _r21)))))) (_qb 30 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r1 _q9) _r13) (_qc 2 14)) _r17) _r18) _r20) (_qc 4 21)) _r22) _q23)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q9 _r11) _r13) _q14) _r17) _r20) (_qc 4 21)) _r22) _q23)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r9 _q11) _q13) _r14) _q17) _q20) (_qc (-4) 21)) _q22) _r23)) (_qg (_qa (_qa (_qa _r1 _q11) _q14) _r18)))))) (_qb 33 (_qb 32 (_qh _q5) (_qh (_qa (_qn (_qk 32)) _q14))) (_qb 34 (_qh (_qa (_qn (_qk 1)) _q2)) (_qh _r23)))) (_qb 38 (_qb 36 (_qh (_qa _q13 _r15)) (_qb 37 (_qh (_qa _q13 _r19)) (_qh (_qa (_qa (_qa (_qa _q5 (_qc (-2) 15)) (_qc (-2) 17)) (_qc 4 19)) _q20)))) (_qb 40 (_qb 39 (_qh (_qa (_qa (_qa _q9 (_qc 2 14)) _r17) _r20)) (_qh (_qa (_qa (_qa _r9 (_qc (-2) 14)) _q17) _q20))) (_qb 41 (_qh (_qa (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 13)) (_qc 4 14)) (_qc 5 15)) (_qc 4 17)) (_qc (-5) 20))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) _r1) (_qc (-88) 5)) (_qc 13 10)) (_qc (-78) 11)) _r12) (_qc 85 13)) (_qc 101 14)) (_qc (-389) 15)) (_qc (-201) 16)) (_qc (-86) 17)) (_qc 573 19)) (_qc 68 20))))))) (_qb 49 (_qb 45 (_qb 43 (_ql (_qo (_qg (_qa (_qk 6) _r21)) (_qg (_qa (_qn (_qk 7)) _q21)))) (_qb 44 (_ql (_qo (_qg (_qa (_qk 3) _r7)) (_qg (_qa (_qn (_qk 4)) _q7)))) (_ql (_qo (_qg (_qa (_qk 5) _r6)) (_qg (_qa (_qn (_qk 6)) _q6)))))) (_qb 47 (_qb 46 (_ql (_qo (_qg (_qa (_qk 10) _r4)) (_qg (_qa (_qn (_qk 11)) _q4)))) _f3) (_qb 48 _f1 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qk 15) _q0) _r11) _r13) _r14) (_qc 2 21))) (_qg (_qa (_qa (_qa (_qa (_qa (_qn (_qk 16)) _r0) _q11) _q13) _q14) (_qc (-2) 21)))))))) (_qb 52 (_qb 50 _f0 (_qb 51 (_ql (_qo (_qg (_qa (_qk 23) _r17)) (_qg (_qa (_qn (_qk 24)) _q17)))) (_ql (_qo (_qg _r19) (_qg (_qa (_qn (_qk 1)) _q19)))))) (_qb 54 (_qb 53 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r1)) (_qg _q1))) (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r0)) (_qg (_qa (_qk 1) _q0))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk 1) _r2)) (_qg (_qa (_qn (_qk 2)) _q2)))) (_ql (_qo (_qg (_qa (_qk 11) _r4)) (_qg (_qa (_qn (_qk 12)) _q4))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0xc5c3028106e006a18583c5e4c660420504e3c00081654385c44444a084204684464440e384c3462401e4c08244c54544c06384e481e086c582e444e105a280434482c3420183816800780068005143e8004384080038002144a2c3c800104265c148000340a2412 0x18ba205d00db02900000000100c9825000000000e2bd437000000002e0ad82f00000000060db029000000000c2cc825000000001e00cc09000000001402c011
  (pC 20838 18 0xaa0065c62128b8cb2431d807f4fea0677f136210100c882544e4b086da02f90b81de8ebe01fdec6d8c484044b739a9cf617658840403220951392c21b680be42e077a3af807f7b1ad2420228d1c0ba3ba397d923e0770593140fc38ce404faae03bcd89d9650a0489fc052122a0b1b13843e80fe9e7017def482b8f8d33c9cb63f0154920ee808be63910c03fa796b1bcfc49941b08549202c688de031302b67b946033a7940ae7e253450a368bbada140ad8e97baa04f394583355aa679bff02fd8703393e8ea32835f54649f4d20ee808be639f807f4f2d6379f89d064da01b5d50607af222b118533aa0c0552445e0f811c774045f31c88e01fd3cb58de7e27364d510418734e4f000c9e88bc8fe738bc674f380bec7240be0dc562da06819f5c39a9cf61705eb8610ac46f403696c0f5e2711608c2dab0627af88e616b38b5185a62af1528e724e32c8d58e442808f4e15c30855615c3c5db2dcc4b681a1299fa0ee16a2b0b2029310945c559218ec03fa79a033c18956164052621288c97455de0aab264300fe9e680cf0625e3a)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f32 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f33 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f38 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f39 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f40 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f41 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f42 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f43 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f44 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= 15+(χ/2)+(-χ)+(-e)+(-g)+(2)*xx \/ 0 <= (-16)+(-(χ/2))+χ+e+g+(-2)*xx) := by clear * - ii;omega
 have f49 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f53 : (0 <= (-2)+(-(χ/2)) \/ 0 <= 1+(χ/2)) := by clear * - ii;omega
 have f54 : (0 <= 1+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f55 : (0 <= 11+(-((r-e)/2)) \/ 0 <= (-12)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((r-e)/2)) (.leaf (uhd i v r w g))))) (.branch 9 (.branch 7 (.leaf ((e+u)/8)) (.branch 8 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf r)))) (.branch 21 (.branch 19 (.leaf u) (.branch 20 (.leaf v) (.leaf w))) (.branch 22 (.leaf xx) (.branch 23 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
end F74L0
namespace F74L1
open ugQ
private def tbl : Lean.RArray Formula := (_qb 26 (_qb 13 (_qb 6 (_qb 3 (_qb 1 (_qh _q14) (_qb 2 (_qh _q9) (_qh _q18))) (_qb 4 (_qh (_qa (_qa (_qk 1) _r14) _r18)) (_qb 5 (_qh (_qa (_qk 1) _r12)) (_qh (_qa (_qa (_qc 2 4) _q12) _r16))))) (_qb 9 (_qb 7 (_qh (_qa (_qa (_qc (-2) 4) _r12) _q16)) (_qb 8 (_qh (_qa (_qa (_qa (_qa _r9 (_qc 3 14)) (_qc 2 15)) (_qc (-4) 18)) _r19)) (_qh _q8))) (_qb 11 (_qb 10 (_qh _q22) (_qh (_qa (_qc 32 2) _r13))) (_qb 12 (_qh (_qa (_qc (-32) 7) _q22)) (_qh (_qa (_qc 32 7) _r22)))))) (_qb 19 (_qb 16 (_qb 14 _fe (_qb 15 (_qh (_qa (_qa (_qa (_qa _q15 _r16) _r17) _q19) _q22)) (_qh (_qa (_qa (_qa (_qa _r15 _q16) _q17) _r19) _r22)))) (_qb 17 (_qh (_qa (_qk 1) _q1)) (_qb 18 (_qh (_qa (_qa (_qc (-8) 5) _q12) _q17)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 5)) _r12) _r17))))) (_qb 22 (_qb 20 (_qh (_qa (_qa (_qa (_qa (_qk 2) _q1) (_qc 8 5)) (_qc (-2) 12)) _r17)) (_qb 21 (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 3) (_qc (-1600) 5)) (_qc (-4458) 7)) _q11) (_qc 200 12)) (_qc 200 17))) (_qh (_qa (_qa _q14 _q16) (_qc (-2) 20))))) (_qb 24 (_qb 23 (_qh _q21) (_qh (_qa (_qk 1) _r21))) (_qb 25 (_qh (_qa (_qc 2 0) _r10)) (_qh (_qa (_qc (-2) 0) _q10))))))) (_qb 39 (_qb 32 (_qb 29 (_qb 27 (_qh (_qa (_qa (_qk 1) _q10) _q20)) (_qb 28 (_qh (_qa (_qc (-2) 6) _q20)) (_ql (_qo (_qg _r20) (_qo (_qg (_qa _r13 _q20)) (_qo (_qg (_qa (_qc 2 6) _r20)) (_qg (_qa (_qa (_qn (_qk 1)) _r10) _r20)))))))) (_qb 30 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r1 _q8) _r12) (_qc 2 13)) _r16) _r17) _r19) (_qc 4 20)) _r21) _q22)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q8 _r10) _r12) _q13) _r16) _r19) (_qc 4 20)) _r21) _q22)))) (_qb 31 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r8 _q10) _q12) _r13) _q16) _q19) (_qc (-4) 20)) _q21) _r22)) (_qg (_qa (_qa (_qa _r1 _q10) _q13) _r17)))) (_qh (_qa (_qn (_qk 32)) _q13))))) (_qb 35 (_qb 33 (_qh (_qa (_qn (_qk 1)) _q2)) (_qb 34 (_qh _r22) (_qh (_qa _q12 _r14)))) (_qb 37 (_qb 36 (_qh (_qa _q12 _r18)) (_ql (_qo (_qg (_qa _r13 _q16)) (_qg (_qa (_qa (_qa _q14 (_qc 2 16)) (_qc (-4) 18)) _r19))))) (_qb 38 (_qh (_qa (_qa (_qa _q8 (_qc 2 13)) _r16) _r19)) (_qh (_qa (_qa (_qa _r8 (_qc (-2) 13)) _q16) _q19)))))) (_qb 46 (_qb 42 (_qb 40 (_qh (_qa (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 12)) (_qc 4 13)) (_qc 5 14)) (_qc 4 16)) (_qc (-5) 19))) (_qb 41 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-141) 1)) (_qc (-141) 10)) _r11) (_qc 520 12)) (_qc 241 13)) (_qc (-948) 14)) (_qc (-341) 15)) (_qc (-661) 16)) (_qc 1211 18)) (_qc 325 19)) (_qc 129 22))) (_ql (_qo (_qg (_qa (_qk 6) _r20)) (_qg (_qa (_qn (_qk 7)) _q20)))))) (_qb 44 (_qb 43 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r0)) (_qg (_qa (_qk 2) _q0)))) _f3) (_qb 45 (_ql (_qo (_qg (_qa (_qk 3) _r6)) (_qg (_qa (_qn (_qk 4)) _q6)))) (_ql (_qo (_qg (_qa (_qk 43) _r17)) (_qg (_qa (_qn (_qk 44)) _q17))))))) (_qb 49 (_qb 47 (_ql (_qo (_qg (_qa (_qk 5) _r5)) (_qg (_qa (_qn (_qk 6)) _q5)))) (_qb 48 (_ql (_qo (_qg (_qa (_qk 10) _r4)) (_qg (_qa (_qn (_qk 11)) _q4)))) _f2)) (_qb 51 (_qb 50 (_ql (_qo (_qg (_qa (_qk 21) _r15)) (_qg (_qa (_qn (_qk 22)) _q15)))) (_ql (_qo (_qg (_qa (_qk 23) _r16)) (_qg (_qa (_qn (_qk 24)) _q16))))) (_qb 52 _f7 _f8))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x420445a40643866400c4868300c0060480e4c4c18580814542c5038204c384e441e4c4e283230243c623c1e5818404c084024020054542e50524804304648068000105e800880078006800580048003343e14248002145c8001204a58421c1828345812283c2c28380004263008 0xa2ec425000000001008b44d00000315c40a9c1b0382e315c40db415000000001a1fa011000012125201bc0f00000000060dac290000150bcc2cd037000000001201bc0f
  (pC 20838 19 0x13d02eabcb2e992a7db7086c809f4742067049034012825acf68c25da05720b710f3f3d40fef76626727225a520a0539e463d85ac40d004a0fb46315112e408e68b0df3f1e95c9c6c080a084fe54949ed147bcee644cba674761067231358965486c42585b92a0b0c8e15564d15894521abc86b875f318a88a03393e0677407eff9a027a2b0328f889066c7f0933ea889c33a3e00ae4e26041d008c88cd014d2409a33a3ce05f3f12aa24c0fe1b64d418c68eb8e7027acecc0578bdc02fb3e6aa4405d61484451634d541f0aaa593456252667f8527024c823a05019d185d19b24280a2b03243e88a490d5e4c278ce8e340cec764279f8dc582b2802b01780ba9288a2b83e6ab0f85bd72d14b888e616c1034012825acf68c25da05720b710f3f3d40fef7662672723405018a98f231ec294b888e616c56a8e0b78ca482bc0aac959ee3a32ed36e051a023d185710692925e10b1850770b4a0d2ca4bc21630a0ee15c009e81755e592a3c5477b8e70874809f474206704ba790e424e4a2bc0aa3a32ed1ce1827d011e8c2c8)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f11 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f32 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f33 : 0 <= (-z) := by clear * - zz;omega
 have f34 : 0 <= e+(-i) := by clear * - ge no;omega
 have f35 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f36 : (0 <= (-g)+r \/ 0 <= i+(2)*r+(-4)*v+(-w)) := by clear * - wv;omega
 have f37 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f38 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f39 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f40 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f41 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f42 : (0 <= (-3)+(-(χ/2)) \/ 0 <= 2+(χ/2)) := by clear * - ii;omega
 have f43 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f44 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f45 : (0 <= 43+(-u) \/ 0 <= (-44)+u) := by clear * - ii;omega
 have f46 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f48 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f49 : (0 <= 21+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f52 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
end F74L1
namespace F74B0
open ugQ
private def tbl : Lean.RArray Formula := (_qb 9 (_qb 4 (_qb 2 (_qb 1 (_qh _q11) (_qh _q6)) (_qb 3 (_qh (_qa (_qa (_qk 1) _r11) _r15)) (_qh (_qa (_qk 1) _r9)))) (_qb 6 (_qb 5 (_qh (_qa (_qa (_qa (_qa _r6 (_qc 3 11)) (_qc 2 12)) (_qc (-4) 15)) _r16)) (_qh _q18)) (_qb 7 (_qh (_qa (_qc 32 5) _r18)) (_qb 8 (_qh (_qa (_qa (_qa (_qk 1) _r1) (_qc 2 2)) _q5)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 4)) _r9) _r14)))))) (_qb 14 (_qb 11 (_qb 10 (_qh (_qa (_qa (_qa (_qa (_qk 2) _q0) (_qc 8 4)) (_qc (-2) 9)) _r14)) (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 2) (_qc (-1600) 4)) (_qc (-4458) 5)) _q8) (_qc 200 9)) (_qc 200 14)))) (_qb 12 (_qh (_qa (_qa _q11 _q13) (_qc (-2) 17))) (_qb 13 (_qh (_qa (_qa (_qk 1) _q7) _q17)) (_qh (_qa (_qn (_qk 32)) _q10))))) (_qb 16 (_qb 15 (_qh (_qa (_qn (_qk 1)) _q1)) (_qh (_qa (_qa (_qa (_qa _q3 (_qc (-2) 11)) (_qc (-2) 13)) (_qc 4 15)) _q16))) (_qb 17 (_qh (_qa _r10 _q13)) (_qb 18 (_qh (_qa (_qa _q11 _q13) _r16)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) _r0) (_qc (-88) 3)) (_qc 13 6)) (_qc (-78) 7)) _r8) (_qc 85 9)) (_qc 101 10)) (_qc (-389) 11)) (_qc (-201) 12)) (_qc (-86) 13)) (_qc 573 15)) (_qc 68 16))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 20817 1 0x9154d6c1608ae11788c161123298880b847428ec1bc0992ce585)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= z := by clear * - zn;omega
 have f6 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f7 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f10 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f11 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f12 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f13 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f14 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f15 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f16 : 0 <= (-g)+r := by clear * - gr;omega
 have f17 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f18 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf (uhd i v r w g)))) (.branch 6 (.branch 5 (.leaf ((e+u)/8)) (.leaf (z/32))) (.branch 7 (.leaf b) (.branch 8 (.leaf χ) (.leaf d))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf u) (.leaf v)) (.branch 17 (.leaf w) (.branch 18 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩
end F74B0
namespace F74B1
open ugQ
private def tbl : Lean.RArray Formula := (_qb 9 (_qb 4 (_qb 2 (_qb 1 (_qh _q10) (_qh _q5)) (_qb 3 (_qh (_qa (_qa (_qk 1) _r10) _r14)) (_qh (_qa (_qk 1) _r8)))) (_qb 6 (_qb 5 (_qh (_qa (_qa (_qa (_qa _r5 (_qc 3 10)) (_qc 2 11)) (_qc (-4) 14)) _r15)) (_qh (_qa (_qc 32 4) _r17))) (_qb 7 (_qh (_qa (_qa (_qa (_qk 1) _r1) (_qc 2 2)) _q4)) (_qb 8 (_qh (_qa (_qk 1) _q0)) (_qh (_qa (_qa (_qa (_qk 1) (_qc 8 3)) _r8) _r13)))))) (_qb 13 (_qb 11 (_qb 10 (_qh (_qa (_qa (_qa (_qa (_qa (_qc (-4458) 2) (_qc (-1600) 3)) (_qc (-4458) 4)) _q7) (_qc 200 8)) (_qc 200 13))) (_qh (_qa (_qa _q10 _q12) (_qc (-2) 16)))) (_qb 12 (_qh (_qa (_qa (_qk 1) _q6) _q16)) (_qh (_qa (_qn (_qk 32)) _q9)))) (_qb 15 (_qb 14 (_qh (_qa (_qn (_qk 1)) _q1)) (_qh _r17)) (_qb 16 (_qh (_qa _r9 _q12)) (_qb 17 (_qh (_qa (_qa _q10 _q12) _r15)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-141) 0)) (_qc (-141) 6)) _r7) (_qc 520 8)) (_qc 241 9)) (_qc (-948) 10)) (_qc (-341) 11)) (_qc (-661) 12)) (_qc 1211 14)) (_qc 325 15)) (_qc 129 17))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 20817 1 0x22e4b18f5020a7c1c22856440c851a02d118e932c078ace385)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f6 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f7 : 0 <= 1+D := by clear * - lo;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f10 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f11 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f12 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f13 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f14 : 0 <= (-z) := by clear * - zz;omega
 have f15 : 0 <= (-g)+r := by clear * - gr;omega
 have f16 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f17 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf ((e+u)/8)))) (.branch 6 (.branch 5 (.leaf (z/32)) (.leaf b)) (.branch 7 (.leaf χ) (.branch 8 (.leaf d) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf u) (.leaf v)) (.branch 16 (.leaf w) (.branch 17 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩
end F74B1
theorem uCD4 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g /\
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact ⟨F74A0.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl,
          F74A1.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl⟩
 have gp:0<g:=by omega
 have help1:=F74T1.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 have help0:=F74T0.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact ⟨F74B0.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away,
          F74B1.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away⟩
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr)⟩
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact ⟨help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv,
          help1 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv⟩
 . exact ⟨help0 kn lg vr un np nv0,
          help1 kn lg vr un np nv0⟩
 . exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va)⟩
variable {d₁ d₂:ℤ}
namespace F75A
open ugQ
private def tbl : Lean.RArray Formula := (_qb 35 (_qb 17 (_qb 8 (_qb 4 (_qb 2 (_qb 1 (_qh _q0) (_qh _q1)) (_qb 3 _fg (_qh _q2))) (_qb 6 (_qb 5 _fd (_qh _q3)) (_qb 7 _ff (_qh _q4)))) (_qb 12 (_qb 10 (_qb 9 (_qh _q5) (_qh _q6)) (_qb 11 (_qh (_qa (_qa _q4 _r3) (_qc (-2) 7))) (_qh (_qa (_qa _r4 _q3) (_qc 2 7))))) (_qb 14 (_qb 13 (_qh _q7) (_qh (_qa _q8 _q0))) (_qb 15 _f6 (_qb 16 (_qh (_qa _q10 (_qc (-32) 11))) (_qh (_qa _r10 (_qc 32 11)))))))) (_qb 26 (_qb 21 (_qb 19 (_qb 18 (_qh (_qa _q6 (_qc (-32) 12))) (_qh (_qa _r6 (_qc 32 12)))) (_qb 20 (_qh (_qa (_qa _q11 _r12) (_qc (-2) 13))) _fa)) (_qb 23 (_qb 22 (_qh (_qa (_qa (_qa (_qa _q8 _r4) _q9) _q6) _r14)) (_qh (_qa (_qa (_qa (_qa _r8 _q4) _r9) _r6) _q14))) (_qb 24 (_qh (_qa (_qa _q3 _q14) (_qc (-8) 15))) (_qb 25 (_qh (_qa (_qa (_qa (_qk 1) _r3) _r14) (_qc 8 15))) (_qh (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 3)) _q16) _r14) (_qc 8 15))))))) (_qb 30 (_qb 28 (_qb 27 (_qh (_qa (_qa _q17 (_qc (-2) 12)) (_qc (-2) 13))) (_qh _q18)) (_qb 29 (_qh (_qa (_qa _q4 _q0) (_qc (-2) 18))) (_qh (_qa (_qk 1) _r19)))) (_qb 32 (_qb 31 (_qh (_qa _q20 (_qc (-2) 21))) (_qh (_qa _r20 (_qc 2 21)))) (_qb 33 (_qh (_qa (_qa (_qk 1) _q20) _q18)) (_qb 34 (_qh (_qa _q18 (_qc (-2) 22))) (_qh (_qa (_qa (_qk 1) _r18) (_qc 2 22))))))))) (_qb 53 (_qb 44 (_qb 39 (_qb 37 (_qb 36 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q3) _q9) _r10) _r6) _r5) _q20) (_qc (-4) 18)) _q19)) (_qg (_qa (_qa (_qa _q10 _r16) _r14) _q20)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q3) _q9) (_qc (-2) 10)) _q16) _r6) _r5) _q14) (_qc (-4) 18)) _q19)) (_qg (_qa (_qa (_qa _r10 _q16) _q14) _r20))))) (_qb 38 (_qh _q10) (_qh _r10))) (_qb 41 (_qb 40 (_qh (_qa (_qa _q4 _r9) _q0)) (_ql (_qo (_qg _q9) (_qg (_qa _q8 _q9))))) (_qb 42 (_ql (_qo (_qg _r2) (_qp (_qg (_qa (_qn (_qk 2)) _q4)) (_qg _r9)))) (_qb 43 (_ql (_qo (_qg (_qa (_qa (_qa _q8 _r4) _q9) _q16)) (_qg (_qa (_qa (_qa _r8 _q4) _r9) _q16)))) (_ql (_qo (_qg _r9) (_qo (_qg (_qa (_qn (_qk 1)) _q0)) (_qg (_qa (_qn (_qk 2)) _q5))))))))) (_qb 48 (_qb 46 (_qb 45 (_ql (_qo (_qg _r3) (_qg (_qa _r0 _r2)))) (_qh _q17)) (_qb 47 (_qh (_qa (_qa _q8 _q9) _q0)) (_qh _q23))) (_qb 50 (_qb 49 (_qh (_qa (_qa (_qa (_qc 2 3) (_qc 2 14)) (_qc (-16) 15)) _q24)) (_qh (_qa (_qk 2) _q24))) (_qb 51 (_qh (_qa (_qa (_qa (_qc 2 3) _q16) _q14) (_qc (-8) 15))) (_qb 52 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-54) 8)) (_qc (-19) 4)) (_qc 19 3)) (_qc 16 9)) (_qc 27 10)) (_qc (-108) 0)) (_qc 38 1)) (_qc 108 2)) (_qc (-174) 17)) (_qc 12 6)) (_qc (-19) 20)) (_qc (-27) 24)) (_qc (-19) 23))) _f4))))) (_qb 62 (_qb 57 (_qb 55 (_qb 54 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r13)) (_qg _q13))) (_ql (_qo (_qg _r8) (_qg (_qa (_qn (_qk 1)) _q8))))) (_qb 56 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r15)) (_qg _q15))) _fb)) (_qb 59 (_qb 58 (_ql (_qo (_qg _r9) (_qg (_qa (_qn (_qk 1)) _q9)))) _fc) (_qb 60 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r21)) (_qg _q21))) (_qb 61 (_ql (_qo (_qg _r22) (_qg (_qa (_qn (_qk 1)) _q22)))) (_ql (_qo (_qg (_qa (_qk 1) _r7)) (_qg (_qa (_qn (_qk 2)) _q7)))))))) (_qb 66 (_qb 64 (_qb 63 _f1 (_ql (_qo (_qg (_qa (_qk 2) _r16)) (_qg (_qa (_qn (_qk 3)) _q16))))) (_qb 65 (_ql (_qo (_qg (_qa (_qk 3) _r7)) (_qg (_qa (_qn (_qk 4)) _q7)))) _f3)) (_qb 68 (_qb 67 (_ql (_qo (_qg (_qa (_qk 3) _r16)) (_qg (_qa (_qn (_qk 4)) _q16)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r20)) (_qg _q20)))) (_qb 69 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r21)) (_qg (_qa (_qk 2) _q21)))) (_qb 70 (_ql (_qo (_qg (_qa (_qk 4) _r18)) (_qg (_qa (_qn (_qk 5)) _q18)))) (_ql (_qo (_qg (_qa (_qk 1) _r8)) (_qg (_qa (_qn (_qk 2)) _q8)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x800c800f208c801d0870488a548810381074386480105048606280123024247258780806102a800a30222c28242a0402245c2848384800388013100e244e1c7a30340004382e2c2030281822800d0c820c0a242c382c24533c7c3830284a18468002802e5468802d802c802b802a40320c3080298028382a08528027802680251016241c80241410503e40848023800b80010c601052105480221c18802180200c143860000880094c3a104e801f483610465086801e182c4054801c801b801a800680088019102c005680188007205c04048017801680158014407e201c50468011547680050000245648400c585040800e202a1456445a24505c5e346a1c80101480031812284c18240c0c206c3c6e800080044434 0x2a34d03d000018186e2fc435000000000000c839000000000c129039000012126820c45b00000100c02ca41d00000000122a206d00000f1bc62cb861020563057030dc5f00000604c8168c31078de3035c18a84d048a20174202881d0000000044048405000000000c129053000000002a3bd03d00001818ee2fcc3b0000101fd426b847000000002820c45b00000a136823c45b000000001036880700000000442c8405000000000c099411000000004202881d0c0c7717ea3bd03d00000214c000840500000000040380590a07f30ee420c45b000000001c18a84d000000001426d047000000000e0c982500000000042c84050000140fe61dc84100001818ee2fc45b000000001426b847000000003030dc5f000000000c09902d00000000261dc8410000000004048405000000001e378c0d000000001e378c5900001818ee2fd477000000174202881d068d6a13560fb027000000000202881d000000001a35a84d00000000160fb027000000003031dc5f
  (pS 35 (pC 22374 9 0x1144000ec54da7ce6c3eab440f51eec416e539cd872145f19dda62e7e26d9626eeb15b331a2600fcd0caab401ce94152619cf09c78945f0e6e56d1da8286785f88a202b6829a9414673c2f245102d5545938d0cf9496673c2d6451006505352828ce785ad48c27102ca7c6b408ce78530803b1fd1174e663404b40aadce6c3d6ccc689803f3432a23a01a94152619cf09c789a560f42af0baad103d4eb5938d80b3abce785b158c219414f8d6815539cf0b588517c677699a99fcc9bbb62a728786ccb804765542d84c98cf29389693970f7001544aaa59b0e454e5170d101083ca6db2a599cf0b49a4e5ce265f2c005512a6785d9a25391cd54a319b7d23a71808b60b3af678569391cd4358c66dc007a531f42dd4ba109ddecf0bf3d783d0abc2a77ec1a6e42ccef2b37654448e6e792e3c4b49cb9c4cbe56111894b3c2ecb159a4e5c32861544b6a59e15a4e5c32c22312aa86785b04ae5b2986318ca375434a3c2a77c28615d21093b2f3f0a478fc011e4dddb2b768d0d9914c04765542da669584c9acf2a1898d0d9914f75665542da669584c9acf2a189ad231be14cbb2cc64abdd544aab19e16b6a) (pS 42 (pC 5990 6 0x801e0bcc08375536a59b0faf510f7620af25a0b9567361c8490bd20dd4c09a0b9f89b6589bbac2e78a0da2d61422f4ea82b6796ac4d2309c40b29f1792d02739e14801e0bcfaad787d58c0aab19e6c3ebd44c3ac15e4b41f29fa4b339e1695821242f48375302686a67f326eed97262414cbb2ccabbd20cb7d6b52d2c31dde4ea) (pS 53 (pC 4449 1 0x1093141b75c17659956baa8e7ec0fdf8c4d) (pS 52 (pS 40 (pC 22375 10 0x98a0dbaf119ada80e785309c40b29f18502339e14961447b0a4bb22aca61890c3d66d2346d83b0aed0cd812ca35e0d3436f2b1764e70d73439e17442754a3cd519382767922bab842f25c40b6287626d673158991d5e140ea276a3e8084726273c2a4423612c4dd0330d1038c92f39e1608c7a9b68027d272d85806e10c4cbdfd2d510ec8539cfb03fa38023bf9cc7c8e884c0e6889539f09c926a624cf35ec57193ca149310ac807e73c26ae2644d544f3e0ea6c005742393139e1521f9b960f42af0a21acce989d6f2267e96a8876c39e7e81fbf8958d145f19dda64e7c2724b71e855e149765458b7151e174426073444a9cf84e491535312635e10bc9599d310ac8071cf3e17376047571ad2726aa235aca0de89b0aea1726073c2a43f372c3b2b6b04330d10196947b602b06cce6c38862e60a2aecfd2d510ed5579cfd9bf8958d4288061929c5a02a0af39e14961447b0ba25d9151019694658c982fc9f692fce785768535ab2752c5b8e8f0ae90ca5a213aa51e6a8c9c13b3c92589ba0661a206aa0632c0560dd9cf0b23abc3c1d4db51f7742393139e15221082be81e589ba1f69afb26073c098220afa079611a1f69afb26073c095831ea6da009f49cb6174426073444a9cf84e49588035312679af62b8c9e50a498856403f39e135713226bc3c1d4d615d08e4a4e785487e6e56) (pC 22375 7 0x1196941b5af001e0beac606d60cf361c43b931c179133f4b5443b59cf3f40fdfc4ac10d8a0dbaa2d61422d056cf0aa4613881653e30a04673c292c288f61497645594c312187acda468db07615da1843d928f192cbd510ec855607f673f80fe8e308eae4561b096550336ee05c381173ab0e78570f8d9a374251d858c259540cdbb814408b6cd2581cf0ae08e19623b91ab0d1002b52f39f19c9246ac344040ea276654c999cf0b14d86451ed004fa4c5b0b00d1d1ee6a618d0324ce630ad1ec8a9ab903c64dc988564029c73cfb023ab89881d4d9489af0b0ae846909e7f20fe49487e6e)) (pC 4454 4 0x3698904b102c54839cb023dde4dc98904b102c44507396047bbc9b025f8a3c1a68bd7db5511058cf4a594ac6ae66120a716891a963be84b03739e7384ec212097e33bb4e5cfb2e9fd937752)))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= r := by clear * - rn;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f12 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f13 : 0 <= k+i := by clear * - ki;omega
 have f14 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f15 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f16 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f17 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f18 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f19 : 0 <= (g/32)+(-(z/32))+(-2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f20 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f21 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f22 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f23 : 0 <= e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f24 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f25 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f26 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f27 : 0 <= xx := by clear * - xn;omega
 have f28 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f29 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f30 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f31 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f32 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f33 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f34 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f35 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f36 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f37 : 0 <= g := by clear * - g0;omega
 have f38 : 0 <= (-g) := by clear * - g0;omega
 have f39 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f40 : (0 <= w \/ 0 <= k+w) := by clear * - zero;omega
 have f41 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f42 : (0 <= k+(-r)+w+D \/ 0 <= (-k)+r+(-w)+D) := by clear * - zl;omega
 have f43 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f44 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f45 : 0 <= d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f46 : 0 <= k+w+i := by clear * - zero ki ii;omega
 have f47 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f48 : 0 <= (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f49 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f50 : 0 <= (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f51 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f52 : (0 <= (-(χ/2)) \/ 0 <= (-1)+(χ/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-(((g-z)/32)/2)) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii;omega
 have f54 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f55 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f56 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f57 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f58 : (0 <= (-r) \/ 0 <= (-1)+r) := by clear * - ii;omega
 have f59 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f60 : (0 <= (-(xx/2)) \/ 0 <= (-1)+(xx/2)) := by clear * - ii;omega
 have f61 : (0 <= (1)+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ii;omega
 have f62 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 have f63 : (0 <= (2)+(-D) \/ 0 <= (-3)+D) := by clear * - ii;omega
 have f64 : (0 <= (3)+(-((r-e)/2)) \/ 0 <= (-4)+((r-e)/2)) := by clear * - ii;omega
 have f65 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f66 : (0 <= (3)+(-D) \/ 0 <= (-4)+D) := by clear * - ii;omega
 have f67 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f68 : (0 <= (-3)+(-(χ/2)) \/ 0 <= (2)+(χ/2)) := by clear * - ii;omega
 have f69 : (0 <= (4)+(-xx) \/ 0 <= (-5)+xx) := by clear * - ii;omega
 have f70 : (0 <= (1)+(-k) \/ 0 <= (-2)+k) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf r) (.leaf a)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 23 (.branch 22 (.leaf (χ/2)) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf d₂)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,f45⟩,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩⟩
end F75A
namespace F75B
open ugQ
private def tbl : Lean.RArray Formula := (_qb 8 (_qb 4 (_qb 2 (_qb 1 (_qh _q0) _fg) (_qb 3 _fd _ff)) (_qb 6 (_qb 5 (_qh (_qa (_qa (_qa (_qa (_qc 2 4) _r5) (_qc 3 0)) _r1) (_qc (-4) 2))) (_qh (_qa _r6 (_qc 32 7)))) (_qb 7 (_qh (_qa (_qa _q8 _q0) (_qc (-2) 9))) (_qh (_qa (_qa (_qk 1) _q10) _q9))))) (_qb 12 (_qb 10 (_qb 9 (_qh (_qa (_qn (_qk 32)) _q6)) (_qh _r11)) (_qb 11 (_qh (_qa _q8 _r6)) (_qh (_qa (_qa _q8 _r5) _q0)))) (_qb 14 (_qb 13 (_qh (_qa (_qa (_qa (_qa (_qc (-2) 8) _q5) (_qc (-2) 0)) (_qc 4 2)) _q12)) (_qh (_qa (_qa (_qk 1) _q13) _r7))) (_qb 15 (_qh (_qa (_qk 2) _q14)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-54) 4)) (_qc (-19) 8)) (_qc 19 3)) (_qc 16 5)) (_qc 27 6)) (_qc (-108) 0)) (_qc 38 1)) (_qc 108 2)) (_qc (-174) 13)) (_qc 12 11)) (_qc (-19) 10)) (_qc (-27) 14)) (_qc (-19) 12)))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 16705 1 0x77343aeec5002d91665ccb5388a219bc67f85)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= i+(-b) := by clear * - bi;omega
 have f2 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f4 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f5 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f6 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f7 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f8 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f9 : 0 <= (-z) := by clear * - zz;omega
 have f10 : 0 <= r+(-g) := by clear * - gr;omega
 have f11 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f12 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f13 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f14 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f15 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 exact cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf k)) (.branch 6 (.leaf w) (.leaf g)))) (.branch 11 (.branch 9 (.branch 8 (.leaf (g/32)) (.leaf r)) (.branch 10 (.leaf xx) (.leaf χ))) (.branch 13 (.branch 12 (.leaf z) (.leaf (uhd i v r w g))) (.branch 14 (.leaf d₁) (.leaf d₂))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩
end F75B
namespace F75L
open ugQ
private def tbl : Lean.RArray Formula := (_qb 47 (_qb 23 (_qb 11 (_qb 5 (_qb 2 (_qb 1 (_qh _q0) (_qh _q1)) (_qb 3 _fg (_qb 4 (_qh _q2) _fd))) (_qb 8 (_qb 6 (_qh _q3) (_qb 7 _ff (_qh _q4))) (_qb 9 (_qh _q5) (_qb 10 (_qh (_qa (_qa _q6 _r3) (_qc (-2) 7))) (_qh (_qa (_qa _r6 _q3) (_qc 2 7))))))) (_qb 17 (_qb 14 (_qb 12 _f6 (_qb 13 (_qh (_qa _q10 (_qc (-32) 11))) (_qh (_qa _r10 (_qc 32 11))))) (_qb 15 (_qh (_qa _q5 (_qc (-32) 12))) (_qb 16 (_qh (_qa _r5 (_qc 32 12))) _fa))) (_qb 20 (_qb 18 (_qh (_qa (_qa (_qa (_qa _q8 _r6) _q9) _q5) _r14)) (_qb 19 (_qh (_qa (_qa (_qa (_qa _r8 _q6) _r9) _r5) _q14)) (_qh (_qa (_qa (_qa (_qk 1) _r3) _r14) (_qc 8 15))))) (_qb 21 (_qh (_qa (_qa (_qa (_qa (_qk 2) (_qc (-2) 3)) _q16) _r14) (_qc 8 15))) (_qb 22 (_qh (_qa (_qa _q17 (_qc (-2) 12)) (_qc (-2) 13))) (_qh _q18)))))) (_qb 35 (_qb 29 (_qb 26 (_qb 24 (_qh (_qa (_qk 1) _r18)) (_qb 25 (_qh (_qa _q19 (_qc (-2) 20))) (_qh (_qa _r19 (_qc 2 20))))) (_qb 27 (_qh (_qa (_qa (_qk 1) _q19) _q21)) (_qb 28 (_qh (_qa _q21 (_qc (-2) 22))) (_qh (_qa (_qa (_qk 1) _r21) (_qc 2 22)))))) (_qb 32 (_qb 30 (_ql (_qo (_qg _r21) (_qo (_qg (_qa _r10 _q21)) (_qo (_qg (_qa _r21 (_qc 2 22))) (_qg (_qa (_qa (_qn (_qk 1)) _r19) _r21)))))) (_qb 31 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r6 _r3) _r9) (_qc 2 10)) _r16) _q5) _q4) _r14) (_qc 4 21)) _r18)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _r6 _r3) _r9) _q10) _q5) _q4) _r19) (_qc 4 21)) _r18)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q6 _q3) _q9) _r10) _r5) _r4) _q19) (_qc (-4) 21)) _q18)) (_qg (_qa (_qa (_qa _q10 _r16) _r14) _q19)))))) (_qb 33 (_qh (_qa (_qn (_qk 32)) _q10)) (_qb 34 (_qh _r5) (_qh (_qa _q3 _r0)))))) (_qb 41 (_qb 38 (_qb 36 (_qh (_qa _q3 _r2)) (_qb 37 (_qh (_qa (_qa (_qa _r6 _r9) (_qc 2 10)) _q4)) (_qh (_qa (_qa (_qa _q6 _q9) (_qc (-2) 10)) _r4)))) (_qb 39 (_qh (_qa (_qa (_qa (_qa (_qa (_qk 2) (_qc 4 6)) (_qc (-2) 3)) (_qc (-5) 9)) (_qc 4 10)) (_qc 5 0))) (_qb 40 (_ql (_qo (_qg (_qa _q6 _r10)) (_qg (_qa (_qa (_qa (_qc 2 6) _r9) _q0) (_qc (-4) 2))))) (_ql (_qo (_qg (_qa _q6 _r10)) (_qo (_qg _r2) (_qp (_qg (_qa (_qn (_qk 1)) _q4)) (_qg (_qa (_qk 1) _r4))))))))) (_qb 44 (_qb 42 (_qh (_qa (_qa (_qa (_qa (_qc (-2) 6) _q9) (_qc (-2) 0)) (_qc 4 2)) _q23)) (_qb 43 (_qh (_qa (_qa (_qk 1) _q17) _r11)) (_qh _q23))) (_qb 45 (_qh (_qa (_qa (_qa (_qc 2 3) (_qc 2 14)) (_qc (-16) 15)) _q24)) (_qb 46 (_qh (_qa (_qk 2) _q24)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-54) 8)) (_qc (-19) 6)) (_qc 19 3)) (_qc 16 9)) (_qc 27 10)) (_qc (-108) 0)) (_qc 38 1)) (_qc 108 2)) (_qc (-174) 17)) (_qc 12 5)) (_qc (-19) 19)) (_qc (-27) 24)) (_qc (-19) 23))))))))) (_qb 71 (_qb 59 (_qb 53 (_qb 50 (_qb 48 (_ql (_qo (_qg (_qa (_qk 5) _r15)) (_qg (_qa (_qn (_qk 6)) _q15)))) (_qb 49 (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r20)) (_qg (_qa (_qk 3) _q20)))) (_ql (_qo (_qg (_qa (_qk 3) _r22)) (_qg (_qa (_qn (_qk 4)) _q22)))))) (_qb 51 (_ql (_qo (_qg (_qa (_qk 12) _r7)) (_qg (_qa (_qn (_qk 13)) _q7)))) (_qb 52 (_ql (_qo (_qg _r17) (_qg (_qa (_qn (_qk 1)) _q17)))) (_ql (_qo (_qg (_qa (_qk 26) _r6)) (_qg (_qa (_qn (_qk 27)) _q6))))))) (_qb 56 (_qb 54 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r19)) (_qg _q19))) (_qb 55 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r20)) (_qg _q20))) (_ql (_qo (_qg (_qa (_qk 22) _r6)) (_qg (_qa (_qn (_qk 23)) _q6)))))) (_qb 57 (_ql (_qo (_qg (_qa (_qk 10) _r7)) (_qg (_qa (_qn (_qk 11)) _q7)))) (_qb 58 (_ql (_qo (_qg (_qa (_qk 21) _r8)) (_qg (_qa (_qn (_qk 22)) _q8)))) (_ql (_qo (_qg (_qa (_qk 23) _r6)) (_qg (_qa (_qn (_qk 24)) _q6)))))))) (_qb 65 (_qb 62 (_qb 60 (_ql (_qo (_qg (_qa (_qk 11) _r7)) (_qg (_qa (_qn (_qk 12)) _q7)))) (_qb 61 (_ql (_qo (_qg (_qa (_qk 36) _r10)) (_qg (_qa (_qn (_qk 37)) _q10)))) (_ql (_qo (_qg _r1) (_qg (_qa (_qn (_qk 1)) _q1)))))) (_qb 63 (_ql (_qo (_qg (_qa (_qk 24) _r8)) (_qg (_qa (_qn (_qk 25)) _q8)))) (_qb 64 (_ql (_qo (_qg (_qa (_qk 6) _r15)) (_qg (_qa (_qn (_qk 7)) _q15)))) (_ql (_qo (_qg (_qa (_qn (_qk 5)) _r20)) (_qg (_qa (_qk 4) _q20))))))) (_qb 68 (_qb 66 (_ql (_qo (_qg (_qa (_qk 4) _r22)) (_qg (_qa (_qn (_qk 5)) _q22)))) (_qb 67 (_ql (_qo (_qg (_qa (_qk 57) _r9)) (_qg (_qa (_qn (_qk 58)) _q9)))) (_ql (_qo (_qg (_qa (_qk 30) _r6)) (_qg (_qa (_qn (_qk 31)) _q6)))))) (_qb 69 (_ql (_qo (_qg (_qa (_qk 14) _r7)) (_qg (_qa (_qn (_qk 15)) _q7)))) (_qb 70 (_ql (_qo (_qg (_qa (_qk 1) _r11)) (_qg (_qa (_qn (_qk 2)) _q11)))) (_ql (_qo (_qg (_qa (_qk 7) _r15)) (_qg (_qa (_qn (_qk 8)) _q15))))))))) (_qb 83 (_qb 77 (_qb 74 (_qb 72 _f0 (_qb 73 (_ql (_qo (_qg (_qa (_qk 49) _r8)) (_qg (_qa (_qn (_qk 50)) _q8)))) (_ql (_qo (_qg (_qa (_qk 73) _r10)) (_qg (_qa (_qn (_qk 74)) _q10)))))) (_qb 75 (_ql (_qo (_qg (_qa (_qk 24) _r7)) (_qg (_qa (_qn (_qk 25)) _q7)))) (_qb 76 (_ql (_qo (_qg (_qa (_qk 7) _r22)) (_qg (_qa (_qn (_qk 8)) _q22)))) (_ql (_qo (_qg (_qa (_qk 2) _r11)) (_qg (_qa (_qn (_qk 3)) _q11))))))) (_qb 80 (_qb 78 (_ql (_qo (_qg (_qa (_qn (_qk 9)) _r20)) (_qg (_qa (_qk 8) _q20)))) (_qb 79 (_ql (_qo (_qg (_qa (_qk 19) _r21)) (_qg (_qa (_qn (_qk 20)) _q21)))) (_ql (_qo (_qg (_qa (_qk 2) _r23)) (_qg (_qa (_qn (_qk 3)) _q23)))))) (_qb 81 (_ql (_qo (_qg (_qa (_qk 63) _r8)) (_qg (_qa (_qn (_qk 64)) _q8)))) (_qb 82 (_ql (_qo (_qg (_qa (_qk 64) _r6)) (_qg (_qa (_qn (_qk 65)) _q6)))) (_ql (_qo (_qg (_qa (_qk 2) _r17)) (_qg (_qa (_qn (_qk 3)) _q17)))))))) (_qb 89 (_qb 86 (_qb 84 (_ql (_qo (_qg (_qa (_qk 15) _r15)) (_qg (_qa (_qn (_qk 16)) _q15)))) (_qb 85 (_ql (_qo (_qg (_qa (_qk 128) _r9)) (_qg (_qa (_qn (_qk 129)) _q9)))) (_ql (_qo (_qg (_qa (_qk 130) _r14)) (_qg (_qa (_qn (_qk 131)) _q14)))))) (_qb 87 (_ql (_qo (_qg (_qa (_qk 31) _r7)) (_qg (_qa (_qn (_qk 32)) _q7)))) (_qb 88 (_ql (_qo (_qg (_qa (_qk 20) _r15)) (_qg (_qa (_qn (_qk 21)) _q15)))) (_ql (_qo (_qg (_qa (_qk 41) _r7)) (_qg (_qa (_qn (_qk 42)) _q7))))))) (_qb 92 (_qb 90 (_ql (_qo (_qg (_qa (_qk 1) _r13)) (_qg (_qa (_qn (_qk 2)) _q13)))) (_qb 91 (_ql (_qo (_qg (_qa (_qk 41) _r10)) (_qg (_qa (_qn (_qk 42)) _q10)))) (_ql (_qo (_qg (_qa (_qk 58) _r9)) (_qg (_qa (_qn (_qk 59)) _q9)))))) (_qb 93 (_ql (_qo (_qg (_qa (_qn (_qk 18)) _r19)) (_qg (_qa (_qk 17) _q19)))) (_qb 94 _fb (_ql (_qo (_qg (_qa (_qk 13) _r7)) (_qg (_qa (_qn (_qk 14)) _q7)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x800880141cbc08ba801b244a24b628b4301c2c201cb038aa1cac0c0a24a818245896289250803c8c0402207c80172448187420722424284a1c7018148004801a800f0808382440283cae80090c3c5c9e244c482e1c94209024841868244e047a2c5404161850506c186e184e4cb8800d34b2509a281a143e30205436004c18861c642022004e4c6a181210511c76482c58628010800e803344a48032549c44541c88803180303c7e802f3826802e0c46802d802c2024802b4c30802a802920a08028348e58828027802628788025084e10488007800c8024802350608022802180200806801f801e3858801d80038006243e00440008801c3c5e8019084618a23ca6040480181050543a8016801580058013281880120c1280112c982c8a4c3e800b800a08505c56000028405c520c0c800244668001800014101442605a 0x201e612ca218c0d00001129562aa81b000000002233bc7f0a10330cea1ac82f0000150e661ac82d000000000807a84b0000000004288001000000000824cc3f000000000403840302822403c606983f000000002a4ec82f00000d23d80fc42b000014186619c82f000000002e29c46700000510c8258c3d00000f17c606b827000000000807a44b000000002840cc3100001527661ac82d000000001645a81b0000000006069815000000000403804f00001618ea1bc82f00000510c8258c0b000000000606983f0000130cea1ac82f0000050448248c0d000000000828984b000000001e2f8c0d000000000000880900000105f02ddc53000000002a1ac82f000000000000dc5300000e1650118405000000001c13a02500000000162aa81b0000000008248c0d000000000a218c0d00000000180fc42b000000000a08900f00000000302ddc57000000004202881700000000101184050000000000008405000000002c31d437000000002619c82f000000000807984b00000000261ac82d00000000302ddc5300000000160dc455000000000202a01700000000261ac82f
  (pS 31 (pS 30 (pC 20833 1 0x90eb904640822c6fb3ab727bf98e99d1827d789) (pS 39 (pC 4449 1 0xd232c4b9d00b5c1885d01fdde008fa604f7fcd) (pS 47 (pC 14182 12 0x2492eef2c8c49a2422db1633bb59a25271bbcb21d268d0845b6306776b344d08d912a0e31308b6c4cceee004f4b1340db16c4630b68d25d4f2689d6065e1f298bb4c240a0ac4325dd14c4b6ee0ca4f21cb98710db370c5617b4a9b6ba9326adb323465ad3eb3f85e808d6acd323479a0bf0652d66fcc7601fdd85e51bb2834c8c2caa0af5545bb19a589a11b241a20e3130c2e4b1733bb8013d2c4d0cd2a6daeb2669c886aca484e6aab0b262f131b264d8b89268e6a8a45e1786ed9aa1724a43b92698f614332985c90ee49a73d857419c8a46730ae8a58392690f615d62855ef1524249485485da64c28d855ed415a294fe17360) (pS 60 (pC 12646 4 0x1c36910c53a4ea2a3eccb4baaa706ef30e240e1b4886c5886b6d35832f0f94e5da4bc4f60067d29342d235d274d6ca600eee9724e3ed8fcbc8e25056e4118cc299b2488ad4777a793f721fbfe6e6) (pS 51 (pC 4417 1 0x1479d28db85) (pS 48 (pS 49 (pC 4433 1 0x33e9a54d23d85) (pS 50 (pC 16742 3 0x1cdc5d4fb00ba07065e12794e5b9761656b5cb753ed464bf8ac2a52ed472627e4ad68e6e322b206da93ee0beb5da8e4c4fa) (pS 52 (pC 8550 2 0xc85c48e620d6da9ed11536efdc4b7fcd95ad1cd0b910d5907684ba748bf52e5d98e4c4fe) (pS 40 (pC 4449 1 0x1a94e312e7402d7528536ef9c4b7fcd) (pS 40 (pC 20855 17 0x1c81b511763aed00a7e6bbd9a6ce6331b6a02498881d858e018ec41b858a8edd818ed03ead2252d515df2d3626d3b5dcbb2842ca4bb0c0ab85715d88c4625fb855e482fe837a3f57794d946634c0d9665d9e7cd1ed04f5de804fd560be7fce02f8df44c598a338aca388c36899cce2009aa62306aee4b3feba6d91a237189136c01354c454d5dfb8967fcdb03037654c274004d00381b51ce33fe8d7016ec0c7cc116ac36a5aa2bbe5a6c4d2181bb437a3a0026801c0da8e719ff440059eba899e21824d5431abb0a01956bb099e86baaaa0722a3fd6498500cab5d84dc64564041cec197a6aea03f5dc991d2626b2880b755132e64e6f44e23dd859e183e3ade5d943e24032ad7714e42764858919aee5c8e9359a369a8292a8145475d6804edf7f50250d85d94fe4bed0e065872227c7033d1e80fd77640bf4534de8f229d9cc17cb0191fb55129ee9a82f0b4cfb019ed0e0032c42466bb7da3c4d459f417f4e454f685a46b6d35617614c738dde5bd23f7c232061ab61a2bcfe808ebb980ae7f1b4d44fa0a2b7b439aaa9da0a795843f9b413d393400528d23c6e8a744ce0f9916959356e51b35965761661f3e948c7441b6d905ca16f393353e504f3de6cb1923718926e9cb946e74d57e07ebbb023a6e824f118d947ad1b1d6d3acce26d86e54f35df58ff6911ccd33d63ae26f973a45a09ebba013d37e195c46364a42d404931103b0b1d6245bc6baf28a61fc2c558f4808aa6947b0a67944c7b14c8cff06083a9431abbc7498a30f713f220d6da976c454d5dfb8967fcdf1f91ee443565db09cd555152617898c01151ee25d54468b9c9b0af289fce14469b98532c2a43006bb719ff90fc56362a221bc513c5c0cfa889cbba83f49898482f1c5ed09d92151cbb4a4c28d7e80) (pC 14199 13 0x1c81b5117662ed00a7e6bbd9a6ce6331b6a02498881d858eb122eb5e514a3f858a81290ee6382c531479edead235a0ce6e5cfe3d847f2bcfb129810ee850463b7a88a85773db1fcf43f99ed8fc533aa529ad4520fe14e8a583a54d20f614ea0a63715140cb59b840fab4894b614d77b927a6c4de4ad690b653ed092521528bb4a4c28d7ee1860bfa6211e8fd5de5365198d30294662e26f973a4da09ebba013d37e195c463660c62119665d9e7cd22d04f5de804fd560be7fce02f8df44c621196719c57c04f498daeef3d56473fe708e37d1b202e5ba197336c108fc7222b2dcf974716002cf44b6ee5b19c123bc862e61ee80330d2b216ca672124a42c58cd772e4749acd1b4d4801986959e90b5cb2020e760cbd357d01faee4c8e9313458262477af4839d2162a012bdcf80fd770827a36800fa0a2a7a25c96250d0467f50d5cc3be828a9e96c96250d5524d85a29c30e6b0528d14a3f8598b8b50124c440ec2c758916f1aebca2987f0b1563d2022a9a51ec2bcc87f225e91c3554e99878af1f971216acbaa8a09262620c022b2198846041195216d5d92cfe27c5e51463f858ab68280)))))) (pC 4449 1 0xe42e4a81bd18be7dbbccd8d))))))) (pC 8545 1 0x4874960041163eceadf98c99d1827d789))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= a := by clear * - an;omega
 have f8 : 0 <= z := by clear * - zn;omega
 have f9 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f12 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f13 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f14 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f15 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f16 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f17 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f18 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f19 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f21 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f24 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f25 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f27 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f28 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f29 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (-xx)+(2)*(xx/2) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f30 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f31 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f32 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f33 : 0 <= (-z) := by clear * - zz;omega
 have f34 : 0 <= e+(-i) := by clear * - ge no;omega
 have f35 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f36 : 0 <= (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f37 : 0 <= r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f38 : 0 <= (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f39 : (0 <= r+(-g) \/ 0 <= (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f40 : (0 <= r+(-g) \/ (0 <= (-v) \/ (0 <= (-1)+a /\ 0 <= (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f41 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f42 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f43 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f44 : 0 <= (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f45 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f46 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f47 : (0 <= (5)+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f48 : (0 <= (-4)+(-(χ/2)) \/ 0 <= (3)+(χ/2)) := by clear * - ii;omega
 have f49 : (0 <= (3)+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f50 : (0 <= (12)+(-((r-e)/2)) \/ 0 <= (-13)+((r-e)/2)) := by clear * - ii;omega
 have f51 : (0 <= (-d₁) \/ 0 <= (-1)+d₁) := by clear * - ii;omega
 have f52 : (0 <= (26)+(-r) \/ 0 <= (-27)+r) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f54 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f55 : (0 <= (22)+(-r) \/ 0 <= (-23)+r) := by clear * - ii;omega
 have f56 : (0 <= (10)+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f57 : (0 <= (21)+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f58 : (0 <= (23)+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f59 : (0 <= (11)+(-((r-e)/2)) \/ 0 <= (-12)+((r-e)/2)) := by clear * - ii;omega
 have f60 : (0 <= (36)+(-g) \/ 0 <= (-37)+g) := by clear * - ii;omega
 have f61 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ii;omega
 have f62 : (0 <= (24)+(-k) \/ 0 <= (-25)+k) := by clear * - ii;omega
 have f63 : (0 <= (6)+(-((e+u)/8)) \/ 0 <= (-7)+((e+u)/8)) := by clear * - ii;omega
 have f64 : (0 <= (-5)+(-(χ/2)) \/ 0 <= (4)+(χ/2)) := by clear * - ii;omega
 have f65 : (0 <= (4)+(-(xx/2)) \/ 0 <= (-5)+(xx/2)) := by clear * - ii;omega
 have f66 : (0 <= (57)+(-w) \/ 0 <= (-58)+w) := by clear * - ii;omega
 have f67 : (0 <= (30)+(-r) \/ 0 <= (-31)+r) := by clear * - ii;omega
 have f68 : (0 <= (14)+(-((r-e)/2)) \/ 0 <= (-15)+((r-e)/2)) := by clear * - ii;omega
 have f69 : (0 <= (1)+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f70 : (0 <= (7)+(-((e+u)/8)) \/ 0 <= (-8)+((e+u)/8)) := by clear * - ii;omega
 have f71 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f72 : (0 <= (49)+(-k) \/ 0 <= (-50)+k) := by clear * - ii;omega
 have f73 : (0 <= (73)+(-g) \/ 0 <= (-74)+g) := by clear * - ii;omega
 have f74 : (0 <= (24)+(-((r-e)/2)) \/ 0 <= (-25)+((r-e)/2)) := by clear * - ii;omega
 have f75 : (0 <= (7)+(-(xx/2)) \/ 0 <= (-8)+(xx/2)) := by clear * - ii;omega
 have f76 : (0 <= (2)+(-(g/32)) \/ 0 <= (-3)+(g/32)) := by clear * - ii;omega
 have f77 : (0 <= (-9)+(-(χ/2)) \/ 0 <= (8)+(χ/2)) := by clear * - ii;omega
 have f78 : (0 <= (19)+(-xx) \/ 0 <= (-20)+xx) := by clear * - ii;omega
 have f79 : (0 <= (2)+(-(uhd i v r w g)) \/ 0 <= (-3)+(uhd i v r w g)) := by clear * - ii;omega
 have f80 : (0 <= (63)+(-k) \/ 0 <= (-64)+k) := by clear * - ii;omega
 have f81 : (0 <= (64)+(-r) \/ 0 <= (-65)+r) := by clear * - ii;omega
 have f82 : (0 <= (2)+(-d₁) \/ 0 <= (-3)+d₁) := by clear * - ii;omega
 have f83 : (0 <= (15)+(-((e+u)/8)) \/ 0 <= (-16)+((e+u)/8)) := by clear * - ii;omega
 have f84 : (0 <= (128)+(-w) \/ 0 <= (-129)+w) := by clear * - ii;omega
 have f85 : (0 <= (130)+(-u) \/ 0 <= (-131)+u) := by clear * - ii;omega
 have f86 : (0 <= (31)+(-((r-e)/2)) \/ 0 <= (-32)+((r-e)/2)) := by clear * - ii;omega
 have f87 : (0 <= (20)+(-((e+u)/8)) \/ 0 <= (-21)+((e+u)/8)) := by clear * - ii;omega
 have f88 : (0 <= (41)+(-((r-e)/2)) \/ 0 <= (-42)+((r-e)/2)) := by clear * - ii;omega
 have f89 : (0 <= (1)+(-(((g-z)/32)/2)) \/ 0 <= (-2)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f90 : (0 <= (41)+(-g) \/ 0 <= (-42)+g) := by clear * - ii;omega
 have f91 : (0 <= (58)+(-w) \/ 0 <= (-59)+w) := by clear * - ii;omega
 have f92 : (0 <= (-18)+(-χ) \/ 0 <= (17)+χ) := by clear * - ii;omega
 have f93 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f94 : (0 <= (13)+(-((r-e)/2)) \/ 0 <= (-14)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf y0) (.branch 20 (.leaf χ) (.leaf (χ/2)))) (.branch 23 (.branch 22 (.leaf xx) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf d₂)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,⟨f24,f25⟩⟩,⟨f26,⟨f27,f28⟩⟩⟩,⟨⟨f29,⟨f30,f31⟩⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩,⟨⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩,⟨⟨f41,⟨f42,f43⟩⟩,⟨f44,⟨f45,f46⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f47,⟨f48,f49⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩,⟨⟨f53,⟨f54,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩,⟨⟨⟨f59,⟨f60,f61⟩⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,⟨f66,f67⟩⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩,⟨⟨⟨⟨f71,⟨f72,f73⟩⟩,⟨f74,⟨f75,f76⟩⟩⟩,⟨⟨f77,⟨f78,f79⟩⟩,⟨f80,⟨f81,f82⟩⟩⟩⟩,⟨⟨⟨f83,⟨f84,f85⟩⟩,⟨f86,⟨f87,f88⟩⟩⟩,⟨⟨f89,⟨f90,f91⟩⟩,⟨f92,⟨f93,f94⟩⟩⟩⟩⟩⟩⟩
end F75L
namespace F75T
open ugQ
private def tbl : Lean.RArray Formula := (_qb 40 (_qb 20 (_qb 10 (_qb 5 (_qb 2 (_qb 1 (_qh _q0) (_qh _q1)) (_qb 3 _fg (_qb 4 (_qh _q2) _fd))) (_qb 7 (_qb 6 (_qh _q3) _ff) (_qb 8 (_qh _q4) (_qb 9 (_qh _q5) (_qh _q6))))) (_qb 15 (_qb 12 (_qb 11 (_qh (_qa (_qa _q4 _r3) (_qc (-2) 7))) (_qh (_qa (_qa _r4 _q3) (_qc 2 7)))) (_qb 13 (_qh _q7) (_qb 14 _f6 (_qh (_qa _q10 (_qc (-32) 11)))))) (_qb 17 (_qb 16 (_qh (_qa _r10 (_qc 32 11))) (_qh (_qa _q6 (_qc (-32) 12)))) (_qb 18 (_qh (_qa _r6 (_qc 32 12))) (_qb 19 _fa (_qh (_qa (_qa (_qa (_qa _q8 _r4) _q9) _q6) _r14))))))) (_qb 30 (_qb 25 (_qb 22 (_qb 21 (_qh (_qa (_qa (_qa (_qa _r8 _q4) _r9) _r6) _q14)) (_qh (_qa (_qa _q15 (_qc (-2) 12)) (_qc (-2) 13)))) (_qb 23 (_qh _q16) (_qb 24 (_qh (_qa (_qa _q4 _q0) (_qc (-2) 16))) (_qh (_qa (_qk 1) _r17))))) (_qb 27 (_qb 26 (_qh (_qa _q18 (_qc (-2) 19))) (_qh (_qa _r18 (_qc 2 19)))) (_qb 28 (_qh (_qa (_qa (_qk 1) _q18) _q16)) (_qb 29 (_qh (_qa _q16 (_qc (-2) 20))) (_qh (_qa (_qa (_qk 1) _r16) (_qc 2 20))))))) (_qb 35 (_qb 32 (_qb 31 (_ql (_qo (_qg _r16) (_qo (_qg (_qa _r10 _q16)) (_qo (_qg (_qa _r16 (_qc 2 20))) (_qg (_qa (_qa (_qn (_qk 1)) _r18) _r16)))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q3) _q9) _r10) _r6) _r5) _q18) (_qc (-4) 16)) _q17)) (_qg (_qa (_qa (_qa _q10 _r21) _r14) _q18))))) (_qb 33 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q3) _q9) (_qc (-2) 10)) _q21) _r6) _r5) _q14) (_qc (-4) 16)) _q17)) (_qg (_qa (_qa (_qa _r10 _q21) _q14) _r18)))) (_qb 34 (_qh (_qa (_qn (_qk 32)) _q10)) (_qh _r6)))) (_qb 37 (_qb 36 (_qh (_qa _q3 _r0)) (_qh (_qa _q3 _r2))) (_qb 38 (_qh _q14) (_qb 39 (_qh _r14) (_qh (_qa (_qa (_qk 1) _q21) _r22)))))))) (_qb 60 (_qb 50 (_qb 45 (_qb 42 (_qb 41 (_qh (_qa (_qa (_qa _q4 _r10) _q0) _q21)) (_ql (_qo (_qg _r2) (_qg (_qa (_qn (_qk 2)) _q4))))) (_qb 43 (_qh (_qa (_qa _q3 _q22) (_qc (-8) 23))) (_qb 44 (_qh (_qa (_qa (_qa (_qk 1) _r3) _r22) (_qc 8 23))) (_qh (_qa (_qa (_qk 1) _r23) (_qc 2 24)))))) (_qb 47 (_qb 46 (_qh (_qa (_qa (_qc 2 3) (_qc (-16) 24)) _q25)) (_ql (_qo (_qg (_qa (_qa (_qa (_qa _q4 _q9) (_qc (-2) 10)) _r5) _q22)) (_qg (_qa (_qa (_qa _q4 (_qc (-2) 10)) _q0) (_qc 2 22)))))) (_qb 48 (_ql (_qo (_qg (_qa _r3 _r21)) (_qp (_qg (_qa (_qa (_qc 2 3) _q21) (_qc (-8) 26))) (_qg (_qa (_qa (_qc (-2) 3) _r21) (_qc 8 26)))))) (_qb 49 (_qh (_qa (_qc 2 3) _q25)) (_qh (_qa (_qa (_qa (_qa (_qc (-2) 4) _q9) (_qc (-2) 0)) (_qc 4 2)) _q27)))))) (_qb 55 (_qb 52 (_qb 51 (_qh (_qa (_qa (_qk 1) _q15) _r11)) (_qh _q27)) (_qb 53 (_qh (_qa (_qk 2) _q25)) (_qb 54 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-54) 8)) (_qc (-19) 4)) (_qc 19 3)) (_qc 16 9)) (_qc 27 10)) (_qc (-108) 0)) (_qc 38 1)) (_qc 108 2)) (_qc (-174) 15)) (_qc 12 6)) (_qc (-19) 18)) (_qc (-27) 25)) (_qc (-19) 27))) (_ql (_qo (_qg (_qa (_qk 1) _r24)) (_qg (_qa (_qn (_qk 2)) _q24))))))) (_qb 57 (_qb 56 (_ql (_qo (_qg (_qa (_qk 31) _r25)) (_qg (_qa (_qn (_qk 32)) _q25)))) (_ql (_qo (_qg (_qa (_qk 31) _r22)) (_qg (_qa (_qn (_qk 32)) _q22))))) (_qb 58 (_ql (_qo (_qg _r7) (_qg (_qa (_qn (_qk 1)) _q7)))) (_qb 59 _f9 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r8)) (_qg _q8)))))))) (_qb 70 (_qb 65 (_qb 62 (_qb 61 (_ql (_qo (_qg _r16) (_qg (_qa (_qn (_qk 1)) _q16)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r19)) (_qg _q19)))) (_qb 63 _fc (_qb 64 (_ql (_qo (_qg _r8) (_qg (_qa (_qn (_qk 1)) _q8)))) (_ql (_qo (_qg _r0) (_qg (_qa (_qn (_qk 1)) _q0))))))) (_qb 67 (_qb 66 (_ql (_qo (_qg (_qa (_qk 36) _r10)) (_qg (_qa (_qn (_qk 37)) _q10)))) (_ql (_qo (_qg (_qa (_qk 4) _r23)) (_qg (_qa (_qn (_qk 5)) _q23))))) (_qb 68 (_ql (_qo (_qg (_qa (_qk 5) _r26)) (_qg (_qa (_qn (_qk 6)) _q26)))) (_qb 69 _f1 (_ql (_qo (_qg (_qa (_qk 38) _r10)) (_qg (_qa (_qn (_qk 39)) _q10)))))))) (_qb 75 (_qb 72 (_qb 71 (_ql (_qo (_qg (_qa (_qk 4) _r26)) (_qg (_qa (_qn (_qk 5)) _q26)))) (_ql (_qo (_qg (_qa (_qk 1) _r11)) (_qg (_qa (_qn (_qk 2)) _q11))))) (_qb 73 (_ql (_qo (_qg (_qa (_qk 32) _r22)) (_qg (_qa (_qn (_qk 33)) _q22)))) (_qb 74 (_ql (_qo (_qg (_qa (_qk 1) _r7)) (_qg (_qa (_qn (_qk 2)) _q7)))) (_ql (_qo (_qg (_qa (_qk 32) _r10)) (_qg (_qa (_qn (_qk 33)) _q10))))))) (_qb 78 (_qb 76 _f0 (_qb 77 (_ql (_qo (_qg (_qa (_qk 39) _r10)) (_qg (_qa (_qn (_qk 40)) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r19)) (_qg (_qa (_qk 1) _q19)))))) (_qb 79 (_ql (_qo (_qg (_qa (_qk 2) _r8)) (_qg (_qa (_qn (_qk 3)) _q8)))) (_qb 80 _fb (_ql (_qo (_qg (_qa (_qk 44) _r22)) (_qg (_qa (_qn (_qk 45)) _q22)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x8001803480480808089e1052402c483e34968029801e80115854802b24400c5a804b5890285058705c586468802680428015382610500402001a1026543e104008068005102854500c48645a803858a0241a802a80174430803c5440288a801b606c1410806b806a80692898806880678066285c806580648063806280618060802f283e805f805e0c5f801f805d805c805b805a802d8059805880578056585c2842209c80550c0a802500500c1480540c56805380528051801300088050804f804e804d804c804a801d8049800f0c4680472882804680451c1880238044800c20288043545f101480418040803f800228402428646e0848803e803d28944836004668868003803b107c4078803a2076803980378036803580338032102e803180301016802e801a544e80041828002e80088010802c800d0c0c105c181280281c92688c8027802480223c8880218020207e58565074242680076c668012801c800b5c841c7218448000403c801980188016085280068009800a80140000041a545e0080800e6c620404384a384c 0x624901500000000264dc83300001326e41ac0370709681fcc22902700000100c023881b00001b18f237dc85000000000202881b0000081fcc22a427000000004431841b00001a21c606d45f00000a10560fbc65000000000e499813000000001647a81d000000003631e88d0302650448148c0d0a8c131ee419bc89000000001e44ac65050bab07de3284050907eb07de3284050000000004038009000000000623901500000000121384030000a806cc22902f0000120dde44a85d098f720cde44a85d0709a81fce3998130a8bea17641fbc8900000706483e8c15000000002c38d44f010a6101500d9845098f720d5c25a83f0d8c781b722ddc8500000000103f984500000a17560fbc650d8c7a21f036e45b000000002a2fa85d00001a21c606d460000000001c26a07700000000142eb83f00001715f02ce45b000000000017880900000000264dc835000000000606d45f00000000203cc83d000000001c2588530692ec08de15a85d0591ea07e41fbc8900001518263dc8330302641f521488530181a405d2148853000000001c26a84300000001500d9845000000002218c02d0000120fd60fbc65000000002017c83700000d25d811bc2b0a0eb00e5c26a07f038e661148138c15000000001c268853000000004202a01b000000000c0994110000181b4606e45b00000e12d03f9845000000003443e46f000000000002a01b00000000302ce45b000000001811bc2b0692eb23d812984500000201c201801b00000000060690170000131ee41ab84b000000002a30584f00000101500d98450181b816ee2cd8570b90a3036c2ad44f07912e12d632a81f00000b07de328405000000001e44b84b000000001647a81f0d8c7816ee2cd8570000000004038403000000000e399813038e661146069015000022024202a01b000000002e428c0d0000141d601dc83700000000241fbc8907912b19540fc83f000000002c2ad44f000000003631e46f00000b19540fc83f000000001e44a85d000000001c26a07f00001b18f443e46f00000000263dc8350000000000008809000000001c25a07f00001b18f036e45b00000000283ac0390000000012148853000000000606901500000000263dc833000000003036e45b000000000e39984500001816ee2cd857000000003631e887000000000202a01b00000000160fbc65
  (pS 46 (pC 4449 1 0xc2d25338ad943b3568481843373680ff5f289) (pS 31 (pC 12641 1 0x940c21dcc7866e4cd3b6910ed62bb170cf5f0709) (pS 47 (pC 8545 1 0x11373dffb68365c2cd5a12a99cf9e1e004f53c811e51) (pS 54 (pC 4449 1 0x8cf130ee9335b912d94d45d684b267af0027a989) (pS 41 (pS 55 (pS 56 (pC 4454 3 0x5d8894c2b45b2ce8129c03fd7800aea6271bb9bd8dc15de94dab6919eb8515e8a61aa9a96a19c6e17b72) (pS 60 (pC 5991 11 0x276640474eb2c75d66a62403990166eab648e5d719a9898838f0608d136c876b8538f06045af79190ed5878620f360cdc8b244435c2c439106c351ea0cdc665db2745e32362da33d5d6162e306404b74a4689b6e4b5c2ae721887e16235543dca6090cc8187d5b5048672c1c96a34b154cf578815efe2d02186404b74aa62430972867ae1628638dc152344db221ae1463cd57ec8b244435c2c40c79aafd915efe4886ac3ae635887e162073b500d77b1b2beb15a5030e810ce431e6a8d222a698d6ada467ae1463cd51a4454d70b5a567ae16120857a1b925b1d99671b857658f24b63b5146e1601fbc63330c6b70af8db8a237857a) (pC 22391 13 0x9d99590d291dad75445aeb3298900e656434a4a334e482b5c66531311319ac4ac8370ad16cb3a04af00fdaf0015ca62612a5bbc17d468f46ada166d70b52dde0befe8acd729fcb16a19eac38e72de2dcacb672ba1866a26159aec5d33d587408619012dd5b769a344db49ae146404b5448b648e56b8588a90db2f4fbfa2b8b1c4503a2e5370dce59eac570b1ce5bc5b9596ce57430cd44c2b35d8ba67ab0e810cfce292c2ad665553397616a5bbc17d22d34fb2203ab0e82da7a31fc2c44338a4b0ab599554ce5d85b08a06fab196e88b4d3edcb0eafb1b1682da7a31fc2c4433f3d4c66b136dd7d16cb311a04af00fdaf0015ca720278ac6c2491c652f2a1de3a91016b8538ca5e54519a72220d70b10e292c02c4d5ea8365322afb032b5c66531be3199c79d836f30fd08f88bf24687561c0bb9b0e5b6cda6bb0cf5075115a6b8512810c82059e8c7f0b10638a21ec29e18a660a31dc29e0284f30a79002b959c679836f30a716b52cdae1611c52580589abccd536550d41b8531c510f614f0c46b0518ee14f014279853c19a5acf65c45a6f1d521d5c8e1682059e8c7f0b10638a21ec29e188d60a31dc29e0284f30a790c2a21af333cf65954310df4e04b066d7e01fb930832025aa34e0d612899b5c2c13f4ecc80d32be1367c03f6bc005729899074b08b4ecd0942f0ae292c02c4d588caeca4bb0baad188b272bb2650c3aa82605889328fe163a1954bbc51164f6684e2d878c31c510f614f0c5330518ee14f014279853c7472))) (pS 63 (pS 74 (pC 4449 1 0x946740bce61b65f8f0d376229a06d19b983fc7c9) (pS 58 (pC 6007 10 0xc70621ec28cd2bf63bc75305af09b92e5b69e8c7f0b10f4334afd8e98829f670b5e1372466151b06cb5450c924ad70b107863c20a31dc29e0cd2bf63a0a7d982d784dc9198546c1b2d51432492b5c2c41e0cd2d67b2e426f1d521d5e41fc2d040b3d18fe1620e615454bbad011e2eeb86a19eae782bcac5da906c1fcef6a242128a54af2b99b5f102b9ec6a03c1cc2a8a9775a0233105dd70d633d5cf057958bd5b50709cb072592f8d8ba6b19eaf80fefe2d00f0c7841463b853c39855152eeb40460bbae1a867ab9e0af2b17ab6a0e13960e4b25f1b174d633d5f01fdfc5a01e430cd2d67b2e7ccd6b49b4acdafb015d13093aaecf2604c938e949cdaf947e2712ba110c2cb006a12f25009f29cad71994c4c7006a12f25009c8e56b8cca62622f74a24e79281ed7b07cc0b1ab0e31e6a885064439ae1620940c351a9e3716908ed62bf9b16beff6b3d5d491f163d0063cd53e63d9ae16b42cdae161057a1b925b1d99670dc2bb432c7925b1da8a1b85802530f471b986ed6283d6725af1b72d70aba110c2cb12b8986c172bb6e9a0d70b1c4ae261b363d6ddb83c6935c2c46aa3611b4793b2650c392aaf8986c172bb6e9a4d70b1c4aabe261b363d6ddb74d26b8588551546f5308ca9d878c15c09ab42d3b3cfb44b25f145645aef353c4c9e430f915cf8441f858884867c2af5a5dc70229b4993b10fab59cdaff3328fc4e3574221859672d1324c63f858e1ccabbd8d957942c85148a6ac3a0b69e8c7f0b110d319a956232a85dee89399084c0b567ab24f5de4c20af4530d54d4b50ce1b85767a72) (pC 5991 6 0x2c73a32c939d0992777730ddadeb7675c2ae8486165ac01a46804f94c5d78cd4fd9363ad01e9f5c81ed34fb4a757585c35963d197425a42832729ae1622cb1e8cba12d7cc7b35dd26dcc59eb8584))) (pC 22647 9 0x2a585542f264986dd48a0b5c2d4b0aa85e5009c88935c2c454b0aa85e503da6c36b5a966d58786b4ea4664986dd4e4381c5aeb3298db00691a01391bb032b5c66531b10e389e769b69d48cd0dbaa88701c5abf1ab6b328c9d80348c850646ec0cad71994c6c4435a75237ce933586c9b44809f03c03f6bc0057298d848084e774ba181324baa086ff8b5d868b1ae5df67a31fc2c44273aa12e8503da6baa62d5acca316837d9e8c7f0b110d1309be8b6598a9e6421292dbfe66d7f63f47c1c9e5323091309be8b65999a44345490e0716bacca63506fb3d18fe162226137d16cb3153cc842532027c0f00fdafec4749c0057299184809a20f360649c7491196b855d0886165971fc1620fc2c71079b030a681e8bd74dde64585ae157382c41f85887cc020bb0ce586171bc90a28a68191c6b8520c5361297983e669c88a35c2c44c0ae00d5c2e34ecf3d1cb0fa90b16e59b5e90fd262612766444a604779d2839b5f28fc4e2574221859672d1324c63f858ed546d340d1f6d06ca610f88ac2b57d46c66518f5500e6616a340d849ef7037c85159d6b8ccbe263a1954136d3d20fe162157549a6c1948361f52156d6336aed6a18b8c2ace637050b327621a291416b8572db4f463f85881ccab398d957942c85148a3561d7382c41f85888644e0bb0ce637050b2162d2336b8598727a74))) (pS 58 (pC 5991 15 0x18e0c47b0a04ae34a7d43b1de749159d70aba12185964144c9319fc2c7012b8d29f5ed81466bc5ad6b3d70b0824ae97b6dbb4c779d29cebc324ae84861659051324c67f0b1c24ae97b6dbb4ca335e3aa93af493085db69e8cfe162271e81e1129811dc74a0e7af947e4e25742430b2c2f0092cf621c4f2a0bae634f131d3d81a3f06b290e115a545d719a9891780495c59ca72eb98d3c4c75000460f1c470284d3ad32bfd80f574b898f8619a57ec74eb2875e13725f85e014689b662eb8cd4c483d0b11916bdfc9cbab19a8c58e76b72d9d7619876ea5e6a6ac30b40866e178059baad923975c66a6262154bb0327db330a0dd304daf008fab8005f518b8c316d0519bc2bd1e18a660a33b853c07844a604771d2839ebe51f93895d090c2cb0bc024b3d88713ca82eb98d3c4c74f6068fc1aca43845695175c66a6245e0125716729cbae634f131d4001183c711c0a134eb4caff603d5d2e263e186695fb1d3aca1d784dc97e178051a26d98bae3353120f42c4645af7f272eac66a31639dadcb675d8661dba979a9ab0c2d0219b85e0166eab648e5d719a98988552ec0c9f6ccc28374c136bc023eae0017d462e31b41446f0af47823c5b48c5e15cb1b070f83594d23c0954cf5e004f531204ae34a7d43ba73858b50cf5c2892b85e4e2350ccb38dc283939901a738425133d78013d4c4cf4e4a08f16d2317857270) (pC 22375 8 0xf2c86948e9d678ebacd4c48bcb21a52519a724175c66a626201e5929811dade941cf5f28fc9c4ae84861659541344c9321fc2c72a8aa37a984654ec3c63d4c66b12b20dc2b45be6c4ba04b300ff5e002ba98984a96ef03f50ac74fb2203ae16c259c0c2b12ca334e492eb8cd4c4c454b7781fa856519ac4bd6ada967ae1612d01856649dde97233ae944ae8486165ad01857fb22ce57203ae44c75a030aff645927203ae44c45486d9615fec8ca6e1b9233d5e617aad29b6dd7d7add03bb7cdd115cd4eac30b416d3d19fc2c43d6a98cb7071ee4e58392d44c2b35d8b667abc40af7f16810d680c2b3488a9aee936e52cf5c6689847e92)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= r := by clear * - rn;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f12 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f13 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f14 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f15 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f16 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f17 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f18 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f19 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f20 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f21 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 <= xx := by clear * - xn;omega
 have f23 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f24 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f25 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f28 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f29 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f30 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (-xx)+(2)*(xx/2) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f31 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f32 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f33 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= u := by clear * - un;omega
 have f38 : 0 <= (-u) := by clear * - un;omega
 have f39 : 0 <= (1)+D+(-n) := by clear * - nd1;omega
 have f40 : 0 <= r+(-g)+i+D := by clear * - lg;omega
 have f41 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr vn iv ii;omega
 have f42 : 0 <= e+n+(-8)*((n+e)/8) := by clear * - near1;omega
 have f43 : 0 <= (1)+(-e)+(-n)+(8)*((n+e)/8) := by clear * - near1;omega
 have f44 : 0 <= (1)+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - near1;omega
 have f45 : 0 <= (2)*e+(-16)*(((n+e)/8)/2)+d₂ := by clear * - near2;omega
 have f46 : (0 <= r+w+(-2)*g+(-a)+n \/ 0 <= r+(-2)*g+i+(2)*n) := by clear * - nv;omega
 have f47 : (0 <= (-e)+(-D) \/ (0 <= (2)*e+D+(-8)*((D+2*e)/8) /\ 0 <= (-2)*e+(-D)+(8)*((D+2*e)/8))) := by clear * - nd2;omega
 have f48 : 0 <= (2)*e+d₂ := by clear * - near2 np en;omega
 have f49 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f50 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f51 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f52 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f53 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f54 : (0 <= (1)+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f55 : (0 <= (31)+(-d₂) \/ 0 <= (-32)+d₂) := by clear * - ii;omega
 have f56 : (0 <= (31)+(-n) \/ 0 <= (-32)+n) := by clear * - ii;omega
 have f57 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f58 : (0 <= (-(xx/2)) \/ 0 <= (-1)+(xx/2)) := by clear * - ii;omega
 have f59 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f60 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f61 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f62 : (0 <= (-r) \/ 0 <= (-1)+r) := by clear * - ii;omega
 have f63 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f64 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f65 : (0 <= (36)+(-g) \/ 0 <= (-37)+g) := by clear * - ii;omega
 have f66 : (0 <= (4)+(-((n+e)/8)) \/ 0 <= (-5)+((n+e)/8)) := by clear * - ii;omega
 have f67 : (0 <= (5)+(-((D+2*e)/8)) \/ 0 <= (-6)+((D+2*e)/8)) := by clear * - ii;omega
 have f68 : (0 <= (-d₁) \/ 0 <= (-1)+d₁) := by clear * - ii;omega
 have f69 : (0 <= (38)+(-g) \/ 0 <= (-39)+g) := by clear * - ii;omega
 have f70 : (0 <= (4)+(-((D+2*e)/8)) \/ 0 <= (-5)+((D+2*e)/8)) := by clear * - ii;omega
 have f71 : (0 <= (1)+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f72 : (0 <= (32)+(-n) \/ 0 <= (-33)+n) := by clear * - ii;omega
 have f73 : (0 <= (1)+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ii;omega
 have f74 : (0 <= (32)+(-g) \/ 0 <= (-33)+g) := by clear * - ii;omega
 have f75 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f76 : (0 <= (39)+(-g) \/ 0 <= (-40)+g) := by clear * - ii;omega
 have f77 : (0 <= (-2)+(-(χ/2)) \/ 0 <= (1)+(χ/2)) := by clear * - ii;omega
 have f78 : (0 <= (2)+(-k) \/ 0 <= (-3)+k) := by clear * - ii;omega
 have f79 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f80 : (0 <= (44)+(-n) \/ 0 <= (-45)+n) := by clear * - ii;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf r)) (.branch 6 (.leaf a) (.leaf z)))) (.branch 10 (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))) (.branch 12 (.branch 11 (.leaf g) (.leaf (g/32))) (.branch 13 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf u) (.branch 16 (.leaf d₁) (.leaf xx))) (.branch 19 (.branch 18 (.leaf y0) (.leaf χ)) (.branch 20 (.leaf (χ/2)) (.leaf (xx/2))))) (.branch 24 (.branch 22 (.leaf D) (.branch 23 (.leaf n) (.leaf ((n+e)/8)))) (.branch 26 (.branch 25 (.leaf (((n+e)/8)/2)) (.leaf d₂)) (.branch 27 (.leaf ((D+2*e)/8)) (.leaf (uhd i v r w g))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩⟩⟩⟩⟩
end F75T
theorem uCD4_75 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact F75A.row ft tw nd no pol src mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help0:=F75T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact F75B.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact F75L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 . exact help0 kn lg vr un np nv0
 . exact F75L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
