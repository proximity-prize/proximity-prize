import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.FlatToll72
set_option Elab.async false
set_option linter.all false
section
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
private abbrev _f0:=(_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-1) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q12) (_qc (-4) 13)) _q14)) (_qg (_qa (_qa (_qa _q7 (_qc (-1) 10)) (_qc (-1) 11)) _q12))))
private abbrev _f1:=(_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-1) 4) (_qc (-1) 5)) (_qc (-1) 6)) (_qc 2 7)) _q8) _q9) (_qc (-1) 10)) (_qc (-1) 11)) (_qc 4 13)) (_qc (-1) 14))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-1) 4) (_qc (-1) 5)) (_qc (-1) 6)) _q7) _q8) _q9) (_qc (-1) 12)) (_qc 4 13)) (_qc (-1) 14)))))
private abbrev _f2:=(_qh (_qa (_qa (_qa (_qa (_qc 3 0) (_qc (-1) 1)) (_qc (-4) 2)) (_qc 2 3)) (_qc (-1) 6)))
private abbrev _f3:=(_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-601) 0) (_qc 172 1)) (_qc 900 2)) (_qc (-318) 3)) (_qc (-150) 4)) (_qc 31 5)) (_qc 64 6)) (_qc 217 7)) (_qc (-19) 9)) (_qc (-118) 11)) (_qc (-32) 12)) (_qc (-65) 15)) (_qc (-100) 16)) (_qc 2 17)) (_qk (-1))))
private abbrev _f4:=(_qh (_qa (_qa (_qa (_qa (_qc (-1) 3) _q4) (_qc (-1) 6)) (_qc (-1) 9)) _q10))
private abbrev _f5:=(_ql (_qo (_qg (_qa (_qa (_qa (_qc (-1) 7) _q10) _q11) (_qc (-1) 12))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-2) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q10) _q11) (_qc (-4) 13)) _q14))))
private abbrev _f6:=(_qh (_qa (_qa (_qa (_qa _q3 (_qc (-1) 4)) _q6) _q9) (_qc (-1) 10)))
private abbrev _f7:=(_qh (_qa (_qa (_qc (-1) 0) (_qc (-1) 2)) (_qk 1)))
private abbrev _f8:=(_ql (_qo (_qg (_qc (-1) 2)) (_qg (_qa _q2 (_qk (-1))))))
private abbrev _f9:=(_ql (_qo (_qg (_qc (-1) 5)) (_qg (_qa _q5 (_qk (-1))))))
private abbrev _fa:=(_qh (_qa (_qc (-1) 5) (_qk 1)))
private abbrev _fb:=(_ql (_qo (_qg (_qa (_qc (-1) 19) (_qk 1))) (_qg (_qa _q19 (_qk (-2))))))
private abbrev _fc:=(_qh (_qa (_qa (_qa (_qc (-1) 19) _q20) (_qc 2 21)) (_qk 1)))
private abbrev _fd:=(_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk (-1)))) (_qg _q22)))
private abbrev _fe:=(_ql (_qo (_qg (_qc (-1) 2)) (_qg (_qa _q4 (_qk (-2))))))
private abbrev _ff:=(_qh (_qa (_qa (_qa (_qa (_qc (-2) 5) (_qc (-1) 10)) _q11) (_qc 8 22)) (_qk 2)))
private abbrev _fg:=(_qh (_qa (_qa _q0 _q4) (_qc (-2) 13)))
private abbrev _fh:=(_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 1))) (_qg (_qa _q22 (_qk (-2))))))
private abbrev _fi:=(_qh (_qa (_qa _q4 (_qc (-1) 5)) (_qc (-2) 18)))
private abbrev _fj:=(_qh (_qa (_qa _q12 _q13) (_qk 1)))
private abbrev _fk:=(_qh (_qa (_qc (-1) 2) _q5))
private abbrev _fl:=(_qh (_qa (_qa (_qa (_qc (-1) 5) (_qc (-1) 10)) (_qc 8 22)) (_qk 1)))
private abbrev _fm:=(_qh (_qa _q7 (_qk (-32))))
private abbrev _fn:=(_qh (_qa (_qc (-1) 14) (_qk 1)))
private abbrev _fo:=(_qh (_qa (_qa (_qa (_qc 2 5) (_qc 2 10)) _q16) (_qc (-16) 22)))
private abbrev _fp:=(_ql (_qo (_qg (_qa (_qc (-1) 23) (_qk (-1)))) (_qg _q23)))
private abbrev _fq:=(_qh (_qa (_qa _q0 _q4) (_qc (-1) 6)))
private abbrev _fr:=(_qh (_qa (_qc (-1) 7) (_qc 32 19)))
private abbrev _fs:=(_qh (_qa (_qc (-1) 9) (_qc 32 20)))
private abbrev _ft:=(_qh (_qa (_qa _q15 (_qc (-2) 20)) (_qc (-2) 21)))
private abbrev _fu:=(_qh (_qa _q11 (_qk 1)))
private abbrev _fv:=(_qh (_qa _q16 (_qk 2)))
private abbrev _fw:=(_qh (_qa (_qa (_qc (-1) 4) _q5) (_qc 2 18)))
private abbrev _fx:=(_qh (_qa _q12 (_qc (-2) 23)))
private abbrev _fy:=(_qh (_qa (_qc (-1) 0) _q5))
private abbrev _fz:=(_qh (_qa _q0 (_qc (-1) 1)))
private abbrev _fA:=(_qh (_qa (_qc (-1) 12) (_qc 2 23)))
private abbrev _fB:=(_qh (_qc (-1) 9))
private abbrev _fC:=(_qh _q0)
private abbrev _fD:=(_qh _q1)
private abbrev _fE:=(_qh _q8)
private abbrev _fF:=(_qh _q9)
open ucl
variable {i b v k r e w g a z u n D d χ : ℤ}
variable {d₁ d₂:ℤ}
namespace FR9x176A
open ugQ
private def tbl : Lean.RArray Formula := (_qb 27 (_qb 13 (_qb 6 (_qb 3 (_qb 1 _fC (_qb 2 _fD (_qh _q2))) (_qb 4 _f7 (_qb 5 (_qh _q5) _fa))) (_qb 9 (_qb 7 (_qh (_qa (_qa _q4 (_qc (-1) 5)) (_qc (-2) 17))) (_qb 8 (_qh _q4) (_qh _q17))) (_qb 11 (_qb 10 (_qh (_qa _q0 _q3)) _f2) (_qb 12 _fE _fF)))) (_qb 20 (_qb 16 (_qb 14 (_qh (_qa (_qc (-1) 7) (_qc 32 18))) (_qb 15 (_qh (_qa _q9 (_qc (-32) 19))) (_qh (_qa (_qc (-1) 9) (_qc 32 19))))) (_qb 18 (_qb 17 (_qh (_qa (_qa (_qa (_qc (-1) 18) _q19) (_qc 2 20)) (_qk 1))) _f6) (_qb 19 _f4 (_qh (_qa (_qa _q5 _q10) (_qc (-8) 21)))))) (_qb 23 (_qb 21 (_qh (_qa (_qa (_qa (_qc (-1) 5) (_qc (-1) 10)) (_qc 8 21)) (_qk 1))) (_qb 22 (_qh (_qa (_qa (_qa (_qc 2 5) _q10) _q11) (_qc (-8) 21))) (_qh (_qa (_qa (_qa (_qa (_qc (-2) 5) (_qc (-1) 10)) _q11) (_qc 8 21)) (_qk 2))))) (_qb 25 (_qb 24 _fu (_qh (_qa (_qa _q15 (_qc (-2) 19)) (_qc (-2) 20)))) (_qb 26 (_qh (_qa (_qa (_qa (_qc 2 5) (_qc 2 10)) _q16) (_qc (-16) 21))) _fv))))) (_qb 41 (_qb 34 (_qb 30 (_qb 28 (_qh _q13) (_qb 29 _fg _fn)) (_qb 32 (_qb 31 (_qh (_qa _q12 (_qc (-2) 22))) (_qh (_qa (_qc (-1) 12) (_qc 2 22)))) (_qb 33 _fj _f0))) (_qb 37 (_qb 35 (_ql (_qo (_qg (_qa (_qa (_qa _q3 (_qc 2 6)) (_qc (-2) 7)) (_qc (-1) 8))) (_qg (_qa (_qa (_qc 2 3) (_qc (-1) 4)) (_qc 2 6))))) (_qb 36 (_qh _q7) (_qh (_qc (-1) 7)))) (_qb 39 (_qb 38 _fq _fe) (_qb 40 (_ql (_qo (_qg (_qc (-1) 2)) (_qg (_qc (-1) 6)))) (_ql (_qo (_qg (_qa (_qa (_qa _q3 (_qc (-1) 4)) _q6) _q11)) (_qg (_qa (_qa (_qa (_qc (-1) 3) _q4) (_qc (-1) 6)) _q11)))))))) (_qb 48 (_qb 44 (_qb 42 (_ql (_qo (_qg (_qc (-1) 6)) (_qo (_qg (_qa _q0 (_qk (-1)))) (_qg (_qa _q8 (_qk (-2))))))) (_qb 43 (_ql (_qo (_qg (_qc (-1) 5)) (_qg (_qa (_qc (-1) 0) (_qc (-1) 2))))) (_qh _q15))) (_qb 46 (_qb 45 (_qh (_qa (_qa _q0 _q3) _q6)) (_ql (_qo (_qg (_qc (-1) 4)) (_qo (_qg (_qa _q4 (_qk (-2)))) (_qo (_qg (_qc (-1) 6)) (_qg (_qa _q6 (_qk (-2))))))))) (_qb 47 (_ql (_qo (_qg (_qc (-1) 2)) (_qo (_qg (_qa (_qa _q3 (_qc 2 6)) (_qk (-1)))) (_qg (_qa (_qa (_qa (_qc 2 3) (_qc (-1) 4)) (_qc 2 6)) (_qk (-2))))))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-58) 0) (_qc (-1) 1)) (_qc 84 2)) (_qc (-19) 3)) (_qc (-37) 4)) (_qc 26 5)) (_qc 17 6)) (_qc 15 7)) (_qc 10 9)) (_qc (-11) 11)) (_qc (-11) 12)) (_qc (-126) 15)) (_qc (-4) 16)) (_qk (-1))))))) (_qb 51 (_qb 49 (_ql (_qo (_qg (_qc (-1) 19)) (_qg (_qa _q19 (_qk (-1)))))) (_qb 50 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk (-1)))) (_qg _q20))) (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk (-1)))) (_qg _q21))))) (_qb 53 (_qb 52 _f9 (_ql (_qo (_qg (_qc (-1) 13)) (_qg (_qa _q13 (_qk (-1))))))) (_qb 54 _fd (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 14))) (_qg (_qa _q22 (_qk (-15))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x801280131c4434680c5c34382826800a0c240804100e142c4c1e50301042084c10382c2c4c301022000680050c22184a24420c44586c2016800800521408282810242824801a8019084e3c302832801824188017303e48202424801680040c14800340321c488015104a34408014383a8006304080112052282c80103c561852800154641c461466800f800e800d800c0402800b2c2e105a0000542c241c145480028000185a100c8009140c8007441030425062241e303c4c60586a104c140a2c50 0x221542018c1500000805ce24984f00000213420180590000000016289c4900002201c2018c15000000000000984b0000021342018c1500000000000088550000000000008807000000002630ac2f000015196630c41100000b14520ca82500000000120f9c4902816a0b6019bc5708066f15ce24b0430109a100c0008c1500000000120ca825000000001c1db437000000002630c41100000000201abc5700000000100b9c49000002134201800100000a0b6019bc570000000002018c15000000000e24b0430000000004268403000000002019bc57
  (pS 33 (pC 20838 12 0x5929c04da9217280df85590589c04da9211a90df85a9b32190afd855aeb84742306e55c1bf1b89d95929c4c84ea9c9a7e098eac37e1764cd11929c04aabce9d616302c0df850ec157129c2ac82c4e0258433cde5858c0b037e16a52d990c857ec2985175c36242230a118372b20df8dc4ecac94e2642754e51413b1211185706fc2eca5390cabacb51106626e5403bf31c389432aeb184148687c6822562bbf41b589432aeb2d414948d029b7e0b871342a2195758c247510cc4d8c0b0077e63871338c8a2b805f8b8c080b44c5f85326b383beb6f2a754bf0b68547402517d33915aa2d62fcd626d26b055d5a548fb7b0aa02062fc2da4d620e6c2fad9f4cead54eb57e6b1348c9ac451df5b7953aa5f85a54a63da2867271685e7056bf84f00dcdc8665996da1d5039f944787d1a40d5f864c4ea72254e48370b88c8e017e2e302029516ad7e1535270c5579e6a153d20ed6afc2da339644a2fb5aa2d157569606fc2da4d49c3155e455d6d0a9e9020b97e16d19da306bd6ab35c5a405b651696fc2ce26919352548a22e36a9674cea0b57e1695298f68ac9c5a1c19d52fe13c0373721a65b44403e569014b2b0f0b17e1753912a7241b85c542660) (pC 20838 13 0x91a8004de8834952bf01c58990e922e0b28bea245240565bf4b594ec6cc618d40492f4554ffbf60b6df90e2c4ea8e8e7a22d0026f437d062fc326266449705a0ec87c614c434956bf0bc26e80a406447b216d506fce624142cf0b5154e784dd31106fa03d90b17e14142cf0b5224b86badd310d25ed4afc2ca8aa73c16b74c61dab5f858932d0adc80a40645b4e1bf90e9cf34142cf0b5156e4731531106fa095f864c482859e16a44b5235151b45b46aa3225cd193c41f21315f522dac0dfd836af9b490214fc41116d77f4b51455781686fc282859e16a22a0809ee59128bed68d6ba5a01b57e12b126d14535d0e822545aa5f8530d73234185d5a265220c64190d0c404d50bf09958918c8444457a10c404d52dbff4dc9b86aa22bb9088c2929245b541403b3b06d5f46e529eb927e5819de9abe80058bf0995841b4a7b4c9c5a1c116d7465e561bf9cf14dcdc93333912a7241b85c580429fe92e64494ed1a38cf346491a258286929da34793525c1690412f85310d2552fc29eb927e65c1171b54b043000a0bd7e16d0c8a8e89620d253b468f26d1eb927e642b6a963a8860014172fc2daa53da64e2d0e080052bf84f00dcdc8e7991be68795045c5a40137b0b06bcb7e167138a650))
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
 0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*D+11*χ+126*d₁+4*d₂-10*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sg0:uhd i v r w g=0:=by simp[uhd,g0]
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f5 : 0 <= e := by clear * - en; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f9 : 0 <= r := by clear * - rn; omega
 have f10 : 0 <= ((r-e)/2) := by clear * - rn er en eu; omega
 have f11 : 0 <= i + k := by clear * - ki; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f17 : 0 <= z + (-32)*(z/32) := by clear * - zd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f23 : 0 <= e + u + (-8)*((e+u)/8) := by clear * - tw; omega
 have f24 : 0 <= (-1)*e + (-1)*u + (8)*((e+u)/8) + (1) := by clear * - tw; omega
 have f25 : 0 <= (2)*e + u + D + (-8)*((e+u)/8) := by clear * - tw en eu lo; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f27 : 0 <= D + (1) := by clear * - tw en eu lo; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f31 : 0 <= xx := by clear * - xn; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f43 : (0 <= k + (2)*w + (-2)*g + (-1)*a \/ 0 <= (2)*k + (-1)*r + (2)*w) := by clear * - mdshift; omega
 have f45 : 0 <= g := by clear * - g0; omega
 have f46 : 0 <= (-1)*g := by clear * - g0; omega
 have f49 : 0 <= i + r + (-1)*w := by clear * - wi; omega
 have f51 : (0 <= (-1)*v \/ 0 <= r + (-2)) := by clear * - z3 vn iv ii; omega
 have f52 : (0 <= (-1)*v \/ 0 <= (-1)*w) := by clear * - z3 vn iv ii; omega
 have f54 : (0 <= k + (-1)*r + w + D \/ 0 <= (-1)*k + r + (-1)*w + D) := by clear * - zl; omega
 have f55 : (0 <= (-1)*w \/ (0 <= i + (-1) \/ 0 <= a + (-2))) := by clear * - pol g0; omega
 have f56 : (0 <= (-1)*e \/ 0 <= (-1)*i + (-1)*v) := by clear * - src g0 eu; omega
 have f57 : 0 <= d₁ := by clear * - pay1 g0 gd zd zn; omega
 have f58 : 0 <= i + k + w := by clear * - zero ki ii; omega
 have f59 : (0 <= (-1)*r \/ (0 <= r + (-2) \/ (0 <= (-1)*w \/ 0 <= w + (-2)))) := by clear * - sm0; by_contra! ha; exact sm0 (by omega) (by omega)
 have f61 : (0 <= (-1)*v \/ (0 <= k + (2)*w + (-1) \/ 0 <= (2)*k + (-1)*r + (2)*w + (-2))) := by clear * - mdthree g0 vn ii iv; omega
 have f62 : 0 <= (-58)*i + (-1)*b + (84)*v + (-19)*k + (-37)*r + (26)*e + (17)*w + (15)*g + (10)*z + (-11)*D + (-11)*χ + (-126)*d₁ + (-4)*d₂ + (-1) := by clear * - bad; omega
 have f63 : (0 <= (-1)*(z/32) \/ 0 <= (z/32) + (-1)) := by clear * - ii; omega
 have f64 : (0 <= (-1)*(((g-z)/32)/2) + (-1) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii; omega
 have f65 : (0 <= (-1)*((e+u)/8) + (-1) \/ 0 <= ((e+u)/8)) := by clear * - ii; omega
 have f66 : (0 <= (-1)*e \/ 0 <= e + (-1)) := by clear * - ii; omega
 have f67 : (0 <= (-1)*xx \/ 0 <= xx + (-1)) := by clear * - ii; omega
 have f68 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f69 : (0 <= (-1)*(χ/2) + (14) \/ 0 <= (χ/2) + (-15)) := by clear * - ii; omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 8 (.branch 6 (.leaf e) (.branch 7 (.leaf w) (.leaf g))) (.branch 9 (.leaf a) (.branch 10 (.leaf z) (.leaf u))))) (.branch 17 (.branch 14 (.branch 12 (.leaf D) (.branch 13 (.leaf χ) (.leaf xx))) (.branch 15 (.leaf y0) (.branch 16 (.leaf d₁) (.leaf d₂)))) (.branch 20 (.branch 18 (.leaf ((r-e)/2)) (.branch 19 (.leaf (g/32)) (.leaf (z/32)))) (.branch 21 (.leaf (((g-z)/32)/2)) (.branch 22 (.leaf ((e+u)/8)) (.leaf (χ/2))))))) ⟨⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨f4,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f16,⟨f17,f18⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨f24,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f32,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f40⟩⟩⟩,⟨⟨f43,⟨f45,f46⟩⟩,⟨⟨f49,f51⟩,⟨f52,f54⟩⟩⟩⟩,⟨⟨⟨f55,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f61,f62⟩⟩⟩,⟨⟨f63,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,f69⟩⟩⟩⟩⟩⟩
end FR9x176A
namespace FR9x176B
open ugQ
private def tbl : Lean.RArray Formula := (_qb 8 (_qb 4 (_qb 2 (_qb 1 _fC _fD) (_qb 3 _fa _f2)) (_qb 6 (_qb 5 (_qh (_qa (_qa _q5 _q9) (_qc (-8) 15))) (_qh (_qa (_qa (_qa (_qa (_qc (-2) 5) (_qc (-1) 9)) _q10) (_qc 8 15)) (_qk 2)))) (_qb 7 (_qh (_qa (_qa (_qa (_qc 2 5) (_qc 2 9)) _q14) (_qc (-16) 15))) (_qh (_qa (_qa _q0 _q4) (_qc (-2) 12)))))) (_qb 12 (_qb 10 (_qb 9 (_qh (_qa (_qa _q11 _q12) (_qk 1))) _fm) (_qb 11 (_qh (_qc (-1) 8)) _fk)) (_qb 14 (_qb 13 (_qh _q13) (_qh (_qa _q4 (_qc (-1) 7)))) (_qb 15 _fq (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-58) 0) (_qc (-1) 1)) (_qc 84 2)) (_qc (-19) 3)) (_qc (-37) 4)) (_qc 26 5)) (_qc 17 6)) (_qc 15 7)) (_qc 10 8)) (_qc (-11) 10)) (_qc (-11) 11)) (_qc (-126) 13)) (_qc (-4) 14)) (_qk (-1))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 16705 1 0x294a736e3ca68063dc52c537158899bc3f85)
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
 0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*D+11*χ+126*d₁+4*d₂-10*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f23 : 0 <= e + u + (-8)*((e+u)/8) := by clear * - tw; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f55 : 0 <= r + (-1)*g := by clear * - gr; omega
 have f58 : 0 <= i + r + (-1)*w := by clear * - wi; omega
 have f61 : 0 <= (-58)*i + (-1)*b + (84)*v + (-19)*k + (-37)*r + (26)*e + (17)*w + (15)*g + (10)*z + (-11)*D + (-11)*χ + (-126)*d₁ + (-4)*d₂ + (-1) := by clear * - bad; omega
 exact cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf z) (.leaf u)) (.branch 11 (.leaf D) (.leaf χ))) (.branch 14 (.branch 13 (.leaf xx) (.leaf d₁)) (.branch 15 (.leaf d₂) (.leaf ((e+u)/8)))))) ⟨⟨⟨⟨f0,f2⟩,⟨f6,f12⟩⟩,⟨⟨f23,f26⟩,⟨f29,f32⟩⟩⟩,⟨⟨⟨f37,f45⟩,⟨f47,f48⟩⟩,⟨⟨f53,f55⟩,⟨f58,f61⟩⟩⟩⟩
end FR9x176B
namespace FR9x176L
open ugQ
private def tbl : Lean.RArray Formula := (_qb 34 (_qb 17 (_qb 8 (_qb 4 (_qb 2 (_qb 1 _fC _fD) (_qb 3 (_qh _q2) _f7)) (_qb 6 (_qb 5 (_qh _q5) _fa) (_qb 7 (_qh (_qa (_qa _q4 (_qc (-1) 5)) (_qc (-2) 17))) (_qh (_qa (_qa (_qc (-1) 4) _q5) (_qc 2 17)))))) (_qb 12 (_qb 10 (_qb 9 _f2 _fE) (_qb 11 _fF (_qh (_qa _q7 (_qc (-32) 18))))) (_qb 14 (_qb 13 (_qh (_qa (_qc (-1) 7) (_qc 32 18))) (_qh (_qa _q9 (_qc (-32) 19)))) (_qb 15 (_qh (_qa (_qc (-1) 9) (_qc 32 19))) (_qb 16 (_qh (_qa (_qa (_qa (_qc (-1) 18) _q19) (_qc 2 20)) (_qk 1))) _f6))))) (_qb 25 (_qb 21 (_qb 19 (_qb 18 _f4 (_qh (_qa (_qa _q5 _q10) (_qc (-8) 21)))) (_qb 20 (_qh (_qa (_qa (_qa (_qc (-1) 5) (_qc (-1) 10)) (_qc 8 21)) (_qk 1))) (_qh (_qa (_qa (_qa (_qc 2 5) _q10) _q11) (_qc (-8) 21))))) (_qb 23 (_qb 22 (_qh (_qa (_qa (_qa (_qa (_qc (-2) 5) (_qc (-1) 10)) _q11) (_qc 8 21)) (_qk 2))) _fu) (_qb 24 (_qh (_qa (_qa _q15 (_qc (-2) 19)) (_qc (-2) 20))) (_qh (_qa (_qa (_qa (_qc 2 5) (_qc 2 10)) _q16) (_qc (-16) 21)))))) (_qb 29 (_qb 27 (_qb 26 _fv _fg) (_qb 28 (_qh _q14) _fn)) (_qb 31 (_qb 30 (_qh (_qa _q12 (_qc (-2) 22))) (_qh (_qa (_qc (-1) 12) (_qc 2 22)))) (_qb 32 _fj (_qb 33 (_qh (_qa _q13 (_qc (-2) 23))) _f0)))))) (_qb 51 (_qb 42 (_qb 38 (_qb 36 (_qb 35 _f1 _fm) (_qb 37 _fB _fk)) (_qb 40 (_qb 39 _fy (_qh _q15)) (_qb 41 (_ql (_qo (_qg (_qc (-1) 13)) (_qo (_qg (_qa (_qc (-1) 7) _q13)) (_qo (_qg (_qa (_qc (-1) 13) (_qc 2 23))) (_qg (_qa (_qa (_qc (-1) 12) (_qc (-1) 13)) (_qk (-1)))))))) (_qh (_qa (_qa (_qa _q4 _q6) (_qc (-2) 7)) (_qc (-1) 8)))))) (_qb 46 (_qb 44 (_qb 43 (_qh (_qa (_qa (_qa (_qc (-1) 4) (_qc (-1) 6)) (_qc 2 7)) _q8)) (_qh (_qa (_qa (_qa (_qa (_qa (_qc 5 0) (_qc 4 4)) (_qc (-2) 5)) (_qc (-5) 6)) (_qc 4 7)) (_qk 2)))) (_qb 45 (_ql (_qo (_qg (_qa _q4 (_qc (-1) 7))) (_qg (_qa (_qa (_qa _q0 (_qc (-4) 2)) (_qc 2 4)) (_qc (-1) 6))))) (_ql (_qo (_qg (_qa _q4 (_qc (-1) 7))) (_qo (_qg (_qc (-1) 2)) (_qg (_qa _q8 (_qk (-1))))))))) (_qb 48 (_qb 47 (_ql (_qo (_qg (_qa _q4 (_qc (-1) 7))) (_qo (_qg (_qc (-1) 2)) (_qg (_qa (_qc (-1) 8) (_qk 1)))))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-58) 0) (_qc (-1) 1)) (_qc 84 2)) (_qc (-19) 3)) (_qc (-37) 4)) (_qc 26 5)) (_qc 17 6)) (_qc 15 7)) (_qc 10 9)) (_qc (-11) 11)) (_qc (-11) 12)) (_qc (-126) 15)) (_qc (-4) 16)) (_qk (-1))))) (_qb 49 (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk 5))) (_qg (_qa _q21 (_qk (-6)))))) (_qb 50 (_ql (_qo (_qg (_qa (_qc (-1) 17) (_qk 10))) (_qg (_qa _q17 (_qk (-11)))))) (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk 4))) (_qg (_qa _q21 (_qk (-5))))))))))) (_qb 59 (_qb 55 (_qb 53 (_qb 52 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 1))) (_qg (_qa _q18 (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 7))) (_qg (_qa _q13 (_qk (-8))))))) (_qb 54 (_ql (_qo (_qg (_qa (_qc (-1) 17) (_qk 11))) (_qg (_qa _q17 (_qk (-12)))))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk (-3)))) (_qg (_qa _q22 (_qk 2))))))) (_qb 57 (_qb 56 (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 6))) (_qg (_qa _q13 (_qk (-7)))))) (_ql (_qo (_qg (_qa (_qc (-1) 23) (_qk 3))) (_qg (_qa _q23 (_qk (-4))))))) (_qb 58 _f9 _fd))) (_qb 63 (_qb 61 (_qb 60 _f8 (_ql (_qo (_qg (_qc (-1) 20)) (_qg (_qa _q20 (_qk (-1))))))) (_qb 62 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 2))) (_qg (_qa _q18 (_qk (-3)))))) (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk 15))) (_qg (_qa _q21 (_qk (-16)))))))) (_qb 65 (_qb 64 (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk 16))) (_qg (_qa _q21 (_qk (-17)))))) (_ql (_qo (_qg (_qa (_qc (-1) 17) (_qk 31))) (_qg (_qa _q17 (_qk (-32))))))) (_qb 66 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 3))) (_qg (_qa _q18 (_qk (-4)))))) (_qb 67 (_ql (_qo (_qg (_qa (_qc (-1) 17) (_qk 32))) (_qg (_qa _q17 (_qk (-33)))))) (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 19))) (_qg (_qa _q13 (_qk (-20)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x8009481e5078185620540c201c42000608768006303a58741054105a205c0806085c105c3050346e346854641426800524224484303e4480547c24424030586c0010205a085a303c800334501852487a501e144a5c701408100e08041c5208588014801318584462801280118010800f446a800e800d800c800b800a004c30424882547e348638381c16084a8000282a80081854383628260c224c1c80071c4680042c2c147240323c4e2c2a48661c1854601052800220122448100c2414800104023c2e0000140a 0xe0c940b0000000008078805000000001c1cb46900000a0c56148c21000000001411c031000008155821ac2b000000001c1cb46f068dec0fd2249c4700000000082980010100e100c608a823000000002a30c463000000001418ac2900000100c0008c1100000000260ed01f000000001821ac2b00000201c2018c11000000002018bc4f0000000012249c4700000000120aa013000000001c1cb03f0000000002018c11
  (pS 33 (pS 34 (pC 16737 1 0xa97e091afe3db095e8b86a8afb7eb35471ec36fe9595) (pC 20839 14 0x9a874235845424c7549226adb40aef202bd7f1817e1f35350e8d112be887a48aa92faa4091ce44d0b40af3102bd5f202b93e6c124a6808647b41d39366a054049c8501fdfd811e1f808e0d49e101501829135523c6493220a2e4e05396ce869ffc7ec79a93c2a0566296ba8ca6d69105170e3019df8cd9c4ad0480c4350517943311063dec9c9ab837e156ac4951795c7a0b4422c2c34124a68290c8f683a726cd40a809390a03fbfb023c3f011c1a9bd28c02b0a76524e4b5d4549c7d01fdfd01fb3db1f958ddd70c927d244145860162450aa2f268acea9f2775c33d300589142cac8cf5a445e579345677e161a1209cac78607a08918e150a70b00fdbb62891eb0aefa8a80938ca03fbfccdd811e1f35f2c611ac245a3646424c7549226aeb413de409f5f4595e6bd117a99fdc41b8578b386755b024690ae35852a2f2291344677e149596868445856eb386755b024698d608831ed45e41b34680fefc292b2d0d088b0adcb88bd04ca40209310df1500d8aebe6387cd5cd159f096026dd0119db51ce64c0b3bd7e1697460505b07c19022556146b62ac2c0b48172044aac28d695585a500c4a30aa1a282237382a00768438550b90b7c2a838364092b2d0b1799553acc947c6b7313322f49672900824c434e4d560362baf98e1f3562da010c8f683a726cd400fb8f6df82e1c460db36a8411d4b0d5d75e7dc38b97e671366d010ab244676d4745b30c6d11856a5950b65a447946e03e7dc99514d85bfe53f1b35d96540acc52d75d79f70e2c5f99c4886b203e12c2716a4c585bdb095706fc2887a7dc1560143b421c2ba392d5942219897401afae2a5f99c4ad69b50e0af0208ea5853f22a47934280fefec08f0e26cdaa06ea585aebaf34e1c5abf33892565a1a111615b97117a099482c25d0de29b7e0b876b38d5ca5fd120c2b6b4817204e9a1f6211d9932ab4b5623134a0189461543f4f47123c2a85c85be1541c09596868445856e6a6866f9448458577d407dc536fe560b87cd6459010c84676d47664caab11856260)) (pC 20833 1 0x40440c212a5daabc35455d63bafc9))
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
 0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*D+11*χ+126*d₁+4*d₂-10*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f5 : 0 <= e := by clear * - en; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f8 : 0 <= (-1)*r + e + (2)*((r-e)/2) := by clear * - er; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f15 : 0 <= g + (-32)*(g/32) := by clear * - gd; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f17 : 0 <= z + (-32)*(z/32) := by clear * - zd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f23 : 0 <= e + u + (-8)*((e+u)/8) := by clear * - tw; omega
 have f24 : 0 <= (-1)*e + (-1)*u + (8)*((e+u)/8) + (1) := by clear * - tw; omega
 have f25 : 0 <= (2)*e + u + D + (-8)*((e+u)/8) := by clear * - tw en eu lo; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f27 : 0 <= D + (1) := by clear * - tw en eu lo; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f33 : 0 <= y0 := by clear * - yn; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f38 : 0 <= xx + (-2)*(xx/2) := by clear * - xn; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f42 : (0 <= (-1)*r + (-1)*e + (-1)*w + (2)*g + a + z + (-1)*u + (-1)*D + (4)*xx + (-1)*y0 \/ 0 <= (-1)*r + (-1)*e + (-1)*w + g + a + z + (-1)*χ + (4)*xx + (-1)*y0) := by clear * - tie; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f49 : 0 <= (-1)*i + e := by clear * - no gp; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f54 : (0 <= (-1)*xx \/ (0 <= (-1)*g + xx \/ (0 <= (-1)*xx + (2)*(xx/2) \/ 0 <= (-1)*χ + (-1)*xx + (-1)))) := by clear * - odd xn; omega
 have f55 : 0 <= r + w + (-2)*g + (-1)*a := by clear * - wm; omega
 have f56 : 0 <= (-1)*r + (-1)*w + (2)*g + a := by clear * - wm; omega
 have f57 : 0 <= (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - wp; omega
 have f58 : (0 <= r + (-1)*g \/ 0 <= i + (-4)*v + (2)*r + (-1)*w) := by clear * - wv; omega
 have f59 : (0 <= r + (-1)*g \/ (0 <= (-1)*v \/ 0 <= a + (-1))) := by clear * - va iv vn ii; omega
 have f60 : (0 <= r + (-1)*g \/ (0 <= (-1)*v \/ 0 <= (-1)*a + (1))) := by clear * - va iv vn ii; omega
 have f61 : 0 <= (-58)*i + (-1)*b + (84)*v + (-19)*k + (-37)*r + (26)*e + (17)*w + (15)*g + (10)*z + (-11)*D + (-11)*χ + (-126)*d₁ + (-4)*d₂ + (-1) := by clear * - bad; omega
 have f62 : (0 <= (-1)*((e+u)/8) + (5) \/ 0 <= ((e+u)/8) + (-6)) := by clear * - ii; omega
 have f63 : (0 <= (-1)*((r-e)/2) + (10) \/ 0 <= ((r-e)/2) + (-11)) := by clear * - ii; omega
 have f64 : (0 <= (-1)*((e+u)/8) + (4) \/ 0 <= ((e+u)/8) + (-5)) := by clear * - ii; omega
 have f65 : (0 <= (-1)*(g/32) + (1) \/ 0 <= (g/32) + (-2)) := by clear * - ii; omega
 have f66 : (0 <= (-1)*xx + (7) \/ 0 <= xx + (-8)) := by clear * - ii; omega
 have f67 : (0 <= (-1)*((r-e)/2) + (11) \/ 0 <= ((r-e)/2) + (-12)) := by clear * - ii; omega
 have f68 : (0 <= (-1)*(χ/2) + (-3) \/ 0 <= (χ/2) + (2)) := by clear * - ii; omega
 have f69 : (0 <= (-1)*xx + (6) \/ 0 <= xx + (-7)) := by clear * - ii; omega
 have f70 : (0 <= (-1)*(xx/2) + (3) \/ 0 <= (xx/2) + (-4)) := by clear * - ii; omega
 have f71 : (0 <= (-1)*e \/ 0 <= e + (-1)) := by clear * - ii; omega
 have f72 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f73 : (0 <= (-1)*v \/ 0 <= v + (-1)) := by clear * - ii; omega
 have f74 : (0 <= (-1)*(((g-z)/32)/2) \/ 0 <= (((g-z)/32)/2) + (-1)) := by clear * - ii; omega
 have f75 : (0 <= (-1)*(g/32) + (2) \/ 0 <= (g/32) + (-3)) := by clear * - ii; omega
 have f76 : (0 <= (-1)*((e+u)/8) + (15) \/ 0 <= ((e+u)/8) + (-16)) := by clear * - ii; omega
 have f77 : (0 <= (-1)*((e+u)/8) + (16) \/ 0 <= ((e+u)/8) + (-17)) := by clear * - ii; omega
 have f78 : (0 <= (-1)*((r-e)/2) + (31) \/ 0 <= ((r-e)/2) + (-32)) := by clear * - ii; omega
 have f79 : (0 <= (-1)*(g/32) + (3) \/ 0 <= (g/32) + (-4)) := by clear * - ii; omega
 have f80 : (0 <= (-1)*((r-e)/2) + (32) \/ 0 <= ((r-e)/2) + (-33)) := by clear * - ii; omega
 have f81 : (0 <= (-1)*xx + (19) \/ 0 <= xx + (-20)) := by clear * - ii; omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf D))))) (.branch 18 (.branch 15 (.branch 13 (.leaf χ) (.branch 14 (.leaf xx) (.leaf y0))) (.branch 16 (.leaf d₁) (.branch 17 (.leaf d₂) (.leaf ((r-e)/2))))) (.branch 21 (.branch 19 (.leaf (g/32)) (.branch 20 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))) (.branch 22 (.leaf ((e+u)/8)) (.branch 23 (.leaf (χ/2)) (.leaf (xx/2))))))) ⟨⟨⟨⟨⟨⟨f0,f2⟩,⟨f3,f4⟩⟩,⟨⟨f5,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f12,f13⟩,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩,⟨⟨⟨f30,f32⟩,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f42,f45⟩,⟨f47,f48⟩⟩,⟨⟨f49,f53⟩,⟨f54,f55⟩⟩⟩,⟨⟨⟨f56,f57⟩,⟨f58,f59⟩⟩,⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩⟩⟩,⟨⟨⟨⟨f65,f66⟩,⟨f67,f68⟩⟩,⟨⟨f69,f70⟩,⟨f71,f72⟩⟩⟩,⟨⟨⟨f73,f74⟩,⟨f75,f76⟩⟩,⟨⟨f77,f78⟩,⟨f79,⟨f80,f81⟩⟩⟩⟩⟩⟩⟩
end FR9x176L
namespace FR9x176T
open ugQ
private def tbl : Lean.RArray Formula := (_qb 30 (_qb 15 (_qb 7 (_qb 3 (_qb 1 _fC (_qb 2 _fD (_qh _q2))) (_qb 5 (_qb 4 _f7 _fa) (_qb 6 _fi _fw))) (_qb 11 (_qb 9 (_qb 8 (_qh _q4) (_qh _q18)) (_qb 10 _f2 _fE)) (_qb 13 (_qb 12 _fF _fr) (_qb 14 _fs _fc)))) (_qb 22 (_qb 18 (_qb 16 _f6 (_qb 17 _f4 (_qh (_qa (_qa _q16 (_qc (-2) 20)) (_qc (-2) 21))))) (_qb 20 (_qb 19 (_qh _q14) (_qh (_qa (_qa _q0 _q4) (_qc (-2) 14)))) (_qb 21 (_qh (_qa (_qc (-1) 15) (_qk 1))) (_qh (_qa _q13 (_qc (-2) 22)))))) (_qb 26 (_qb 24 (_qb 23 (_qh (_qa (_qc (-1) 13) (_qc 2 22))) (_qh (_qa (_qa _q13 _q14) (_qk 1)))) (_qb 25 (_qh (_qa _q14 (_qc (-2) 26))) (_qh (_qa (_qa (_qc (-1) 14) (_qc 2 26)) (_qk 1))))) (_qb 28 (_qb 27 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-1) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q13) (_qc (-4) 14)) _q15)) (_qg (_qa (_qa (_qa _q7 (_qc (-1) 10)) (_qc (-1) 12)) _q13)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qc (-1) 7) _q10) _q12) (_qc (-1) 13))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-2) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q10) _q12) (_qc (-4) 14)) _q15))))) (_qb 29 _fm _fB))))) (_qb 45 (_qb 37 (_qb 33 (_qb 31 _fk (_qb 32 _fy (_qh _q16))) (_qb 35 (_qb 34 (_qh (_qa (_qa _q3 (_qc (-1) 4)) _q6)) (_qh (_qa (_qa (_qc (-1) 3) _q4) (_qc (-1) 6)))) (_qb 36 (_qh (_qa (_qa (_qa _q0 _q4) (_qc (-1) 7)) _q12)) _fe))) (_qb 41 (_qb 39 (_qb 38 (_qh _q10) (_qh (_qc (-1) 10))) (_qb 40 (_ql (_qo (_qg (_qa (_qa (_qa (_qa _q4 _q6) (_qc (-2) 7)) (_qc (-1) 8)) _q11)) (_qg (_qa (_qa (_qa _q0 _q4) (_qc (-2) 7)) (_qc 2 11))))) _fx)) (_qb 43 (_qb 42 (_qh (_qa (_qa (_qc (-1) 11) (_qc 2 23)) (_qk 1))) (_qh (_qa (_qa _q5 _q11) (_qc (-8) 24)))) (_qb 44 (_qh (_qa (_qa (_qa (_qc (-1) 5) (_qc (-1) 11)) (_qc 8 24)) (_qk 1))) (_qh (_qa _q24 (_qc (-2) 25))))))) (_qb 53 (_qb 49 (_qb 47 (_qb 46 (_qh (_qa (_qa (_qc (-1) 24) (_qc 2 25)) (_qk 1))) (_qh (_qa (_qa (_qc 2 5) _q17) (_qc (-16) 25)))) (_qb 48 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-58) 0) (_qc (-1) 1)) (_qc 84 2)) (_qc (-19) 3)) (_qc (-37) 4)) (_qc 26 5)) (_qc 17 6)) (_qc 15 7)) (_qc 10 9)) (_qc (-11) 12)) (_qc (-11) 13)) (_qc (-126) 16)) (_qc (-4) 17)) (_qk (-1)))) (_ql (_qo (_qg (_qa (_qc (-1) 25) (_qk 1))) (_qg (_qa _q25 (_qk (-2)))))))) (_qb 51 (_qb 50 _f9 (_ql (_qo (_qg (_qc (-1) 14)) (_qg (_qa _q14 (_qk (-1))))))) (_qb 52 (_ql (_qo (_qg (_qc (-1) 3)) (_qg (_qa _q3 (_qk (-1)))))) (_ql (_qo (_qg (_qc (-1) 0)) (_qg (_qa _q0 (_qk (-1))))))))) (_qb 57 (_qb 55 (_qb 54 _fd (_ql (_qo (_qg (_qc (-1) 26)) (_qg (_qa _q26 (_qk (-1))))))) (_qb 56 (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk (-1)))) (_qg _q3))) (_ql (_qo (_qg (_qc (-1) 18)) (_qg (_qa _q18 (_qk (-1)))))))) (_qb 59 (_qb 58 _fb _f8) (_qb 60 (_ql (_qo (_qg (_qa (_qc (-1) 14) (_qk 1))) (_qg (_qa _q14 (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk 2))) (_qg (_qa _q3 (_qk (-3))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x38760c7808741c4e686c0c6e140a586a0c6608041462605a143c083c3c283824304618444c18386418424c1c284a20146056645a4c721026342e541c3036006800060c1234341c382c4e3826242080054810080610445c528004100a1c188003040280024870501a8001284c8000243a000064601408 0x4248403000000001a17b05100000000302dac570000000002018c1300000000222ec02300000000222ec041
  (pC 20838 12 0x38b6901640293fa68e80c484652515105f966d2be360a06880b211b79c826ac15e4ec4677e3b771352a2621e82c858b381757f20a1947c10c57ed431224180115272ac18ea959445d6848afc2c285e754ab3429409c2f8ed05181aa1a1094483819f2057910df80d0c4f4e500124e368bc265cc750a4e527b21113974f9d61350338fb259b0d7d86ef9a2392d3d3c7d4d79565117309a8181a1368acefe9f88ecd80690940646644672ab1ccf39560c6d259dfd3fd5c9b05d0169e95a2f0d0130a5257fea5566881385ddb04ba72a276b9091f8965117309a8181b68acefd3e242434b494064451a672ab1aaf560c6d159dfd3fd5c9b1abad5b8cbe17504c0ea25661685a81385d19b208ce5581628e083f1a1c3404f6921b3d677e9f3f8dc5204fa405795d7d461d24fe5e40af1e1bf01a189c0d8740eb4292501194945438b6a4be9a42d21322dfc364b4202c8053474640928be40af0cf0df947c4ce)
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
 0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*D+11*χ+126*d₁+4*d₂-10*z := by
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
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f8 : 0 <= (-1)*r + e + (2)*((r-e)/2) := by clear * - er; omega
 have f9 : 0 <= r := by clear * - rn; omega
 have f10 : 0 <= ((r-e)/2) := by clear * - rn er en eu; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f31 : 0 <= xx := by clear * - xn; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f38 : 0 <= xx + (-2)*(xx/2) := by clear * - xn; omega
 have f39 : 0 <= (-1)*xx + (2)*(xx/2) + (1) := by clear * - xn; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f41 : (0 <= (-1)*g + u + D + (-1)*χ \/ 0 <= r + e + w + (-2)*g + (-1)*a + (-1)*z + u + D + (-4)*xx + y0) := by clear * - tie; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f49 : 0 <= (-1)*i + e := by clear * - no gp; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f55 : 0 <= k + (-1)*r + w := by clear * - kn; omega
 have f56 : 0 <= (-1)*k + r + (-1)*w := by clear * - kn; omega
 have f57 : 0 <= i + r + (-1)*g + D := by clear * - lg; omega
 have f58 : (0 <= (-1)*v \/ 0 <= r + (-2)) := by clear * - vr iv vn ii; omega
 have f59 : 0 <= u := by clear * - un; omega
 have f60 : 0 <= (-1)*u := by clear * - un; omega
 have f62 : (0 <= r + w + (-2)*g + (-1)*a + n \/ 0 <= i + r + (-2)*g + (2)*n) := by clear * - nv; omega
 have f63 : 0 <= D + (-2)*(n/2) := by clear * - nd1; omega
 have f65 : 0 <= (-1)*n + (2)*(n/2) + (1) := by clear * - nd1; omega
 have f66 : 0 <= e + n + (-8)*((n+e)/8) := by clear * - near1; omega
 have f67 : 0 <= (-1)*e + (-1)*n + (8)*((n+e)/8) + (1) := by clear * - near1; omega
 have f68 : 0 <= ((n+e)/8) + (-2)*(((n+e)/8)/2) := by clear * - near1; omega
 have f69 : 0 <= (-1)*((n+e)/8) + (2)*(((n+e)/8)/2) + (1) := by clear * - near1; omega
 have f70 : 0 <= (2)*e + d₂ + (-16)*(((n+e)/8)/2) := by clear * - near2; omega
 have f73 : 0 <= (-58)*i + (-1)*b + (84)*v + (-19)*k + (-37)*r + (26)*e + (17)*w + (15)*g + (10)*z + (-11)*D + (-11)*χ + (-126)*d₁ + (-4)*d₂ + (-1) := by clear * - bad; omega
 have f74 : (0 <= (-1)*(((n+e)/8)/2) + (1) \/ 0 <= (((n+e)/8)/2) + (-2)) := by clear * - ii; omega
 have f75 : (0 <= (-1)*e \/ 0 <= e + (-1)) := by clear * - ii; omega
 have f76 : (0 <= (-1)*xx \/ 0 <= xx + (-1)) := by clear * - ii; omega
 have f77 : (0 <= (-1)*k \/ 0 <= k + (-1)) := by clear * - ii; omega
 have f78 : (0 <= (-1)*i \/ 0 <= i + (-1)) := by clear * - ii; omega
 have f79 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f80 : (0 <= (-1)*(xx/2) \/ 0 <= (xx/2) + (-1)) := by clear * - ii; omega
 have f81 : (0 <= (-1)*k + (-1) \/ 0 <= k) := by clear * - ii; omega
 have f82 : (0 <= (-1)*((r-e)/2) \/ 0 <= ((r-e)/2) + (-1)) := by clear * - ii; omega
 have f83 : (0 <= (-1)*(g/32) + (1) \/ 0 <= (g/32) + (-2)) := by clear * - ii; omega
 have f84 : (0 <= (-1)*v \/ 0 <= v + (-1)) := by clear * - ii; omega
 have f85 : (0 <= (-1)*xx + (1) \/ 0 <= xx + (-2)) := by clear * - ii; omega
 have f86 : (0 <= (-1)*k + (2) \/ 0 <= k + (-3)) := by clear * - ii; omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))))) (.branch 20 (.branch 16 (.branch 14 (.leaf χ) (.branch 15 (.leaf xx) (.leaf y0))) (.branch 18 (.branch 17 (.leaf d₁) (.leaf d₂)) (.branch 19 (.leaf ((r-e)/2)) (.leaf (g/32))))) (.branch 23 (.branch 21 (.leaf (z/32)) (.branch 22 (.leaf (((g-z)/32)/2)) (.leaf (χ/2)))) (.branch 25 (.branch 24 (.leaf (n/2)) (.leaf ((n+e)/8))) (.branch 26 (.leaf (((n+e)/8)/2)) (.leaf (xx/2))))))) ⟨⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨⟨f4,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f12,f13⟩⟩,⟨⟨f14,f16⟩,⟨f18,f20⟩⟩⟩⟩,⟨⟨⟨f21,⟨f22,f28⟩⟩,⟨⟨f31,f32⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f45,f47⟩⟩⟩⟩⟩,⟨⟨⟨⟨f48,⟨f49,f53⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f62,f63⟩⟩,⟨⟨f65,f66⟩,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨⟨f69,f70⟩,⟨f73,f74⟩⟩,⟨⟨f75,f76⟩,⟨f77,f78⟩⟩⟩,⟨⟨⟨f79,f80⟩,⟨f81,f82⟩⟩,⟨⟨f83,f84⟩,⟨f85,f86⟩⟩⟩⟩⟩⟩
end FR9x176T
theorem flatRow9x176 (ft:Frame 5 0 i b v k r e w g a z u n D)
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
 0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*D+11*χ+126*d₁+4*d₂-10*z := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact FR9x176A.row ft tw nd no pol src mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help0:=FR9x176T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact FR9x176B.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FR9x176L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 . exact help0 kn lg vr un np nv0
 . exact FR9x176L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
variable {i b v k r e w g a z u n D d χ : ℤ}
variable {d₁ d₂:ℤ}
namespace FR9x341A
open ugQ
private def tbl : Lean.RArray Formula := (_qb 30 (_qb 15 (_qb 7 (_qb 3 (_qb 1 _fC (_qb 2 _fz _fD)) (_qb 5 (_qb 4 (_qh _q2) _f7) (_qb 6 (_qh _q5) _fa))) (_qb 11 (_qb 9 (_qb 8 _fi (_qh _q4)) (_qb 10 (_qh _q18) (_qh (_qa _q0 _q3)))) (_qb 13 (_qb 12 _f2 _fE) (_qb 14 _fF (_qh (_qa _q7 (_qc (-32) 19))))))) (_qb 22 (_qb 18 (_qb 16 _fr (_qb 17 (_qh (_qa _q9 (_qc (-32) 20))) _fs)) (_qb 20 (_qb 19 (_qh (_qa (_qa _q19 (_qc (-1) 20)) (_qc (-2) 21))) _fc) (_qb 21 _f6 _f4))) (_qb 26 (_qb 24 (_qb 23 (_qh (_qa (_qa _q5 _q10) (_qc (-8) 22))) _fl) (_qb 25 (_qh (_qa (_qa (_qa (_qc 2 5) _q10) _q11) (_qc (-8) 22))) _ff)) (_qb 28 (_qb 27 _fu _ft) (_qb 29 _fo _fv))))) (_qb 45 (_qb 37 (_qb 33 (_qb 31 (_qh _q13) (_qb 32 _fg (_qh _q14))) (_qb 35 (_qb 34 _fn _fx) (_qb 36 _fA _fj))) (_qb 41 (_qb 39 (_qb 38 _f0 _f5) (_qb 40 _f1 (_ql (_qo (_qg (_qa (_qa (_qa _q3 (_qc 2 6)) (_qc (-2) 7)) (_qc (-1) 8))) (_qg (_qa (_qa (_qc 2 3) (_qc (-1) 4)) (_qc 2 6))))))) (_qb 43 (_qb 42 (_qh _q7) (_qh (_qc (-1) 7))) (_qb 44 (_qh (_qc (-1) 17)) _fq)))) (_qb 53 (_qb 49 (_qb 47 (_qb 46 _fe (_ql (_qo (_qg (_qc (-1) 2)) (_qg (_qc (-1) 6))))) (_qb 48 (_ql (_qo (_qg (_qa (_qa (_qa _q3 (_qc (-1) 4)) _q6) _q11)) (_qg (_qa (_qa (_qa (_qc (-1) 3) _q4) (_qc (-1) 6)) _q11)))) (_ql (_qo (_qg (_qc (-1) 6)) (_qo (_qg (_qa _q0 (_qk (-1)))) (_qg (_qa _q8 (_qk (-2))))))))) (_qb 51 (_qb 50 (_ql (_qo (_qg (_qc (-1) 5)) (_qg (_qa (_qc (-1) 0) (_qc (-1) 2))))) (_qh _q15)) (_qb 52 (_qh (_qa (_qa _q0 _q3) _q6)) (_ql (_qo (_qg (_qc (-1) 4)) (_qo (_qg (_qa _q4 (_qk (-2)))) (_qo (_qg (_qc (-1) 6)) (_qg (_qa _q6 (_qk (-2))))))))))) (_qb 57 (_qb 55 (_qb 54 (_ql (_qo (_qg (_qc (-1) 2)) (_qo (_qg (_qa (_qa (_qc (-1) 3) (_qc (-2) 6)) (_qk 1))) (_qg (_qa (_qa (_qa (_qc 2 3) (_qc (-1) 4)) (_qc 2 6)) (_qk (-2))))))) _f3) (_qb 56 (_ql (_qo (_qg (_qa (_qc (-1) 21) (_qk (-1)))) (_qg _q21))) _fd)) (_qb 59 (_qb 58 _f9 (_ql (_qo (_qg (_qc (-1) 13)) (_qg (_qa _q13 (_qk (-1))))))) (_qb 60 _fp (_ql (_qo (_qg (_qc (-1) 20)) (_qg (_qa _q20 (_qk (-1))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x801f802780511c4e4c2608081050343e8040144a2c32343c384c040400080c16102880302832184e800b80331058104a18585022103e003e102a8009802c1c4c086a4038445600141c50184a802280668065282a8064800e8063806280618008801180603840344e805f805e805d8029805c805b805a006004028024805980580c6a801e800480572c30805680550c5e80543046805380528050804f8020804e804d804c804b804a804980488047804680458044804380428041803f803e803d803c803b803a105a803980078016803818602828803710108036546e803580348000140c1c548032100e28388031802f802e802d384e0c2a802b801a344800003474284c802a80282c348026801438422428085a143204168025242080121462802380210c50105e0c28801d2018801c2c4c24221472801b4812241a801980181868140e2c5e206030445c76800c80171068800d8015507880138003403a800a8010800f8006800530488001304a58708002 0xb0e3115e01dbc6500806305d62fa42109027115e01dbc65000000000a31a83900000908cc2e905b000000000a1cac3300001115e01cbc650000041a462fa8290000030ae22bbc65000008184c34900f0b0e3115e01cbc3700000000040380630000040440309859000005136c19c03b040327155a26b04900000100c60ba82900000000042e800105052503e01cbc3700000000042d806100806305d62fa41b000000001030940f0000000010309869000007155027b04b000008184834940f00000000082d8c510000161c6a37d07900000908d414946301852b17ce2ab04b00000a0ace2ab04b000000000c268c29000000002e3bd871000000001211905b000000002c38d46f00001204e22ba42300000100c60b905100000000141cac3300000100c60ba42900000000100c9c5300000000201cbc65030d2216c004905900000518d41ca423000006184000905900000503d41ca42300000000162fa421018560004404841702816a0bd20d902b00000100c60bd8710000100ed61a9433088af00ede32ac4d00000416c000880900000216c0338417000000001414940f00000216c000841700001204e22bbc37000000000c308001000000000614ac5f000000001c21b04900002319c4048417000000001a26b0490a8df41e66139c530000041a442d800100000000062fa82900000216c02c84030000000000008c67000000002c38d0790a8de715660fd027000000002c19c03b000000004404840300000000222ba423088af00ede32b843000000001027b04b00000000260fd027000000001414946300000000042d840300001115de32b04b0000000000008863000000000c2e905b00000216c00084030505650ce22bbc6500000000201da41b00000000040484170b0e2502d417a41b00000b17ce2ab04b09026e10da1ea423000000004404841700000000141594330000000010309c55088af00e5e1bb04b00001204dc21b43d00000000100c9c5500000100c60bac5f00000502d417a41b00000000222bbc3700001115e01cbc3700000000042d800100000000201cbc37000000001c21b43d000000000e2ab04b000000000000880900001115e01dbc650a8de715660ed02500000000222bbc650000000002018c17
  (pS 37 (pS 39 (pC 4454 11 0x6a0582339124ff5e41b34d533a082be7891024f1a46ed9a6a2c2919ed85c48d81608ce4493fd7906cd354ce820af9e26e10c560982aa929c67c83fa03c3bcd00e6132fb9f618ceac8804190b963da26c1520cac67b61740a8e9ccf0b20608a905e943fbf8ae7f3740804180d2d06fbc289b054832d19ed85d0818f64598d07736067b90c9c6cc03fdbc0d339189c02010601b963da263269a467b617002a16e18ac47aa66ac894dbad38cdcc295f206059898e473d1816ac8b8dede5417d94d361f4700976877736bb9cdf46b18c882c0ed85118b67427359ece8d56b3aa1add88b9bb7b84757852399d991d221b427d8d2617b74018e09ea480673a22966a0a894b867b7e027cb8999800d99ea4acaafe9cb56fb35ba89cea03fdbf405f36817c1bca83c828b6cd9c6ea60e09dfd56f88fd8f441864e75444e2940cf7e09f7f93a293279929c658edee8fdfad8f374030d19d6274a9c67b7e0479b13a3e4b45b66ce37530704efeab73cd0619324ea8b0652819efc13eff2744c8482929c658eddd1fb1c476b1ba01836e1b62d839538cf6fc08f362744c5ec2c30a2048535cf14d34d40cf6c2e2c0206489621e29a69a819ed85c17ad5e8b06a3f4c769140af6f00fe5e7e2ba3785efcb8998da93ea44876f56e7d346ee) (pC 12646 12 0x8119e0bb66a95a4df60dde6ba03fdbb9bb8922e8f1d6a6635cf7285a118c882d59ed85102542878d2376d4585433db0bd3108119e0bb66a95a4df60dde6ba03fdbb9bb8922e8f1d6a6635cf7285a118c882d59ed85102542878d2376d4585433db0bd314c102849a3695ba78293257811f6f0017e5e8606f6b1b7086dbb4ecb0d7cc4693192dd91d6376ea656249b064b044f733ae7d141512960cf6f32e27452eb74e646b85c61a226502f4a1fdff448f6a24f87d1d00c1b651ca89c719ece0af7fce0ae5f9ba040313d40f86c31d8ec3642232d99edf009eef33231b809b010625bef0a262232919ed85c01b4853eea774732df51685ea99adb0a27b3cd034c225bb22df0a43b755bae3f63cd061939d51138a5033df827dfe4e8a4c84bc869844b76531dbdd1fbf5b1e6e8061a33ac4e9538cf6fc08f362742f61618526c121114d73c54d40cf6c2e2c04d8324444b10f1535033db0b803574fba9dd1ccb7d4b39c36fbc2d6d85ed7886dbb4ecb0d7cc4693192dd91d6376ea65624341864c82966a0a894ac67b7f827c589d01b411d99d7964c8d62a6582f4a1fdfea24f97d4c9ee7a3a00f5ce9e9b70da8cab06919ece0af7fce0ae5f9ba040313d40f86c31d8ec3642232d99edf009eef33231b809b010625bef0a262232919ed85c01b4853eea774732df51685ea99adb0a27b7ce096c05b3709c07b7b397bb23b98d0619324ea8b0652819efc13eff2744c84d1e704b606428f6f008f2f1895da18aed64740306dc36c5b072a719edf811e6c4e85ec2c30a0c13d495cd9452cdc54d5d01fedc005797138b01360c91112c43c54d40cf6c29366853eea77734b46300e8bc5296b6c2f6c17a65abd155fa47825be98ec915ede01fcbd891dae7e2ba4785efcb8998da93ea44876f56e7d346ee)) (pS 38 (pC 4454 9 0x201266a95bcb8f33a082be7e7857631a207484976e34cf6e2017d8c4e2218ac1305552551db376e80fdceb48f1110324e746970b466a09e90a8a6b867b61743960598e473500c0d4a42742857cf2bf8dd062720230f85d19dbeba88109fafe9c83632464cf6e180ce89e56af60b08f0b46ca09cbb70c4744f0bd71a36aa9290f1dbdd1fb2b1e184f34775ab4d4f32af74cdb0baa74c064aa3476f747efd6c79b1a614eb4b361336c2f033b4490a50057d78623a37878d53a60325518064711f5e6c8ee63543618d84c2b4ef03894376efc4f2f137b058471242edc311d13c3c6ab56c874a79956ca76d85d5882b46c241495468eddd1fb1c476b1b71e4145b66d4ea60e09dfd56f88fd8f4440c921a5a4c43c5226a867b61744c848292a8b1dbba3f6388ed6374081920221d2d078a44d50cf6c2e8e582c23892176fa8fe8623a37838be7eb4b41bec06fd90754db0bbad5e) (pS 39 (pS 47 (pC 4454 10 0xd33d53380fca9a2a03b7ab506d636d5a6a79957ba66d8530e429d6966c266d85bd82c23892176e188e89e16211f85dd882b46c241495468eddd1fb1c476b1b73e4b45b66d4ea60e09dfd56e79bac10b1675c9645b8a521db39d589d132120a4aa2c76ee8fd8e23b58dd1ac34701d22dd2a86dcae6c4e85ec2c30a61c8535ccb34d336c2e2c061e4896219669a66d85c1ca25d08c654b336d5740d1bc2c423f0bbad78) (pC 12646 11 0x43158260aaa4aa85a9155641fed80e6f0997dcf618cf1161099703054cc83558d49db9523b9cc1f9b8d103a424bb71a67b7100bec627819aec8c253336f208f470346f0edc8d8da15b162acb25b4d88c6d88eae967e2348eec420608567f4eb41714a867b75027b389e5aaec8c2532939c313f4f984fa31bc395c5eb6d15551d9d56d1549dbd5b9c411cc43f08eeb5a28c74e002519aba990a66dfc966f559a22000a66125db8f33db8805f6313c0cd764612999b79047a381a37876e46c6d68c55964b69b116db11d5d2cfc4691dd8b400856e141836ca395138e33d9c15eff9c15cbf378036a35185e1cae2f5b68aaa8eceab68aa4edeadce208e621f84775ad1eab2b5827a7cc3b2ac7525db8623a2634c4f56bc6c7ba6e3bed944acbb7e47eee2796ab5826bb22a59db79047a381a37858847e17778c1f25a0199668552cd5634876dd6e633531a65b4e981df953454076f56e7d346c6f484977db2da8e5dbe9b189e066bb22a595b79047a381a37858847e17778c42010601b963da2632448cf6c2f2d576454b2932e189f87e613e8f37872b898e261dbf63aada2a63b76b738613d1bbad6010093354ade525c819ede81fd1c509ec63440e9092edc699edc402fb189c40a85b862b11eaa29d36eb4e33730a57c81816626391cc9a3030b52c8dedca82fad9b1b804bb43bb9b5dce6fa358c68246076c288c5b3a139acf6746ab59d50d6ec45cddbdc23abc291ccecc8e910da13ec6930bdba6003667a92b2abfa72d5becd6ea273a80ff6fd017cda05f06f2b431acb48976442394d0db0a27876fa7e8746d49595570da51561db55a16b4a47750)) (pS 47 (pC 4454 10 0x1a67aa6701f953454076f56a0dac6dab4d4f32af74cdb0a61c853ad2cd84cdb0bc0ced124294015f5e188e8de0a1b0987098569d8371286eddf89e5e26f60b08e2485db8623a2786ab56c874a79956ca76d85d56211f85dd882b46c241495468eddd1fb1c476b1b73e4b45b66d4ea60e09dfd56e79bac10b1675c9645b8a521db39d589d132120a4aa2c76ee8fd8e23b58dd1ac34701d22dd2a86dcae6c4e85ec2c30a61c8535ccb34d336c2e2c061e4896219669a66d85c1ca25d08c654b336d5740d1bc2c423f0bbad78) (pC 16742 14 0x862b04c15549550b522aac83fdb01cde132fb9ec319e22c2132e060a9a0c6ab1a83b6e39fddb98de902c109a760d8c9113322017f5c4f033442e7c4c53d44fd7b43f87d03f48f00ad436971b076fd919525db8623a277320ca15947a69b112d83bfd2d0e23346349350d3bed96d23530a5b77e27ad89e5aa2173e2c270ce13f5fa915f28e1f47858847e17778d5662084cb811565cad0643a558dadb0bab108182159fd3ad05c52a19edd409ece2796baa885cf89cbb7f513f5a1fc3f40fcd1e1cae2f5b68aaa8eceab68aa4edeadce208e621f84775ad14badd301351ae171a0ca05e943fbfe891ed449f0fa20299816084d3b06c6489999100bfae27819a2173e2629ea27ebda1fc3e81fa47800a86d2e360edfb232a4bb70c4744ee6419404a3d34d8896c1dfe9687119a31a7a02a1a77db2da46a61536efc4f5b13cb5442e7c584e19c27ebf522be51c3e8f0b108fc2eef1aacc435dc05660455972b4190e9563736c2ea6419404a346dd5164a75a91eff307f3fd63f346e62d00215b85060db28e544e38cf67057bfe70572fcde00da8d4617872b8bd6da2aaa3b3aada2a93b7ab7388239887e11dd6b47aacad609e9f30ecab1d4976e188e898d313d5af1b1ee9b8efb6512b2edf91fbb89e5aad609a3d73e282edfd44fd687f0fd03f347858847e17778c1f2800ccb81d989b98d5635676f3047b987f2bc8ee7cc3f33d532da74c0efca9a2a03b7ab73e9a3637a424bbed96d472edf4d8c4f03347ae7c4c5dbfa89fad0fe1fa07e68f0b108fc2eef18b9746389876fd8eab6652a3b76b738613d1b1a41806e58f74de071286d85e5aeaa3d73e272edfd44fd687f0fd03f347878b583546d42dc34988da51521db11d3aad0b5a52b1a499aa56f30aaa9496ed4abdbddcdd909ec63637a424bb6ed462edf4d8c4e20542dc31588f5514e9b75a719b9852be40c0b3131c8e64d18185a9646f6e5417d6cd8dc1a3141ef80339d1b911b350544a5edb51c389c1a6ccf7cb2abfa4396adf66b751376f6edfa1f9b47e0de56848a8c635998ee5a7c52db51c3851bc3c50)))))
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
 0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*D+32*χ+65*d₁+100*d₂-2*(uhd i v r w g)+19*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sg0:uhd i v r w g=0:=by simp[uhd,g0]
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f1 : 0 <= i + (-1)*b := by clear * - bi; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f5 : 0 <= e := by clear * - en; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f9 : 0 <= r := by clear * - rn; omega
 have f10 : 0 <= ((r-e)/2) := by clear * - rn er en eu; omega
 have f11 : 0 <= i + k := by clear * - ki; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f15 : 0 <= g + (-32)*(g/32) := by clear * - gd; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f17 : 0 <= z + (-32)*(z/32) := by clear * - zd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f19 : 0 <= (g/32) + (-1)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - gd zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f23 : 0 <= e + u + (-8)*((e+u)/8) := by clear * - tw; omega
 have f24 : 0 <= (-1)*e + (-1)*u + (8)*((e+u)/8) + (1) := by clear * - tw; omega
 have f25 : 0 <= (2)*e + u + D + (-8)*((e+u)/8) := by clear * - tw en eu lo; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f27 : 0 <= D + (1) := by clear * - tw en eu lo; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f31 : 0 <= xx := by clear * - xn; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f33 : 0 <= y0 := by clear * - yn; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f41 : (0 <= (-1)*g + u + D + (-1)*χ \/ 0 <= r + e + w + (-2)*g + (-1)*a + (-1)*z + u + D + (-4)*xx + y0) := by clear * - tie; omega
 have f42 : (0 <= (-1)*r + (-1)*e + (-1)*w + (2)*g + a + z + (-1)*u + (-1)*D + (4)*xx + (-1)*y0 \/ 0 <= (-1)*r + (-1)*e + (-1)*w + g + a + z + (-1)*χ + (4)*xx + (-1)*y0) := by clear * - tie; omega
 have f43 : (0 <= k + (2)*w + (-2)*g + (-1)*a \/ 0 <= (2)*k + (-1)*r + (2)*w) := by clear * - mdshift; omega
 have f45 : 0 <= g := by clear * - g0; omega
 have f46 : 0 <= (-1)*g := by clear * - g0; omega
 have f48 : 0 <= (-1)*(uhd i v r w g) := by clear * - sg0; omega
 have f49 : 0 <= i + r + (-1)*w := by clear * - wi; omega
 have f51 : (0 <= (-1)*v \/ 0 <= r + (-2)) := by clear * - z3 vn iv ii; omega
 have f52 : (0 <= (-1)*v \/ 0 <= (-1)*w) := by clear * - z3 vn iv ii; omega
 have f54 : (0 <= k + (-1)*r + w + D \/ 0 <= (-1)*k + r + (-1)*w + D) := by clear * - zl; omega
 have f55 : (0 <= (-1)*w \/ (0 <= i + (-1) \/ 0 <= a + (-2))) := by clear * - pol g0; omega
 have f56 : (0 <= (-1)*e \/ 0 <= (-1)*i + (-1)*v) := by clear * - src g0 eu; omega
 have f57 : 0 <= d₁ := by clear * - pay1 g0 gd zd zn; omega
 have f58 : 0 <= i + k + w := by clear * - zero ki ii; omega
 have f59 : (0 <= (-1)*r \/ (0 <= r + (-2) \/ (0 <= (-1)*w \/ 0 <= w + (-2)))) := by clear * - sm0; by_contra! ha; exact sm0 (by omega) (by omega)
 have f60 : (0 <= (-1)*v \/ (0 <= (-1)*k + (-2)*w + (1) \/ 0 <= (2)*k + (-1)*r + (2)*w + (-2))) := by clear * - mdthree g0 vn ii iv; omega
 have f62 : 0 <= (-601)*i + (172)*b + (900)*v + (-318)*k + (-150)*r + (31)*e + (64)*w + (217)*g + (-19)*z + (-118)*D + (-32)*χ + (-65)*d₁ + (-100)*d₂ + (2)*(uhd i v r w g) + (-1) := by clear * - bad; omega
 have f63 : (0 <= (-1)*(((g-z)/32)/2) + (-1) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii; omega
 have f64 : (0 <= (-1)*((e+u)/8) + (-1) \/ 0 <= ((e+u)/8)) := by clear * - ii; omega
 have f65 : (0 <= (-1)*e \/ 0 <= e + (-1)) := by clear * - ii; omega
 have f66 : (0 <= (-1)*xx \/ 0 <= xx + (-1)) := by clear * - ii; omega
 have f67 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f69 : (0 <= (-1)*(z/32) \/ 0 <= (z/32) + (-1)) := by clear * - ii; omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf D))))) (.branch 18 (.branch 15 (.branch 13 (.leaf χ) (.branch 14 (.leaf xx) (.leaf y0))) (.branch 16 (.leaf d₁) (.branch 17 (.leaf d₂) (.leaf (uhd i v r w g))))) (.branch 21 (.branch 19 (.leaf ((r-e)/2)) (.branch 20 (.leaf (g/32)) (.leaf (z/32)))) (.branch 22 (.leaf (((g-z)/32)/2)) (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨f16,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩,⟨⟨⟨f40,f41⟩,⟨f42,f43⟩⟩,⟨⟨f45,f46⟩,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨⟨f51,f52⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩,⟨⟨⟨f60,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,f69⟩⟩⟩⟩⟩⟩
end FR9x341A
namespace FR9x341B
open ugQ
private def tbl : Lean.RArray Formula := (_qb 24 (_qb 12 (_qb 6 (_qb 3 (_qb 1 _fC (_qb 2 _fz _fD)) (_qb 4 _f7 (_qb 5 _fa _fi))) (_qb 9 (_qb 7 _fw (_qb 8 _f2 _fE)) (_qb 10 _fF (_qb 11 (_qh (_qa _q7 (_qc (-32) 19))) _fr)))) (_qb 18 (_qb 15 (_qb 13 _fs (_qb 14 _fc _f6)) (_qb 16 _f4 (_qb 17 _fl _ff))) (_qb 21 (_qb 19 _fu (_qb 20 _ft _fo)) (_qb 22 _fv (_qb 23 (_qh _q13) _fg))))) (_qb 36 (_qb 30 (_qb 27 (_qb 25 _fn (_qb 26 _fx _fA)) (_qb 28 _fj (_qb 29 _f0 _f5))) (_qb 33 (_qb 31 _fm (_qb 32 _fB _fk)) (_qb 34 (_qh (_qa (_qa (_qa (_qa (_qc (-2) 0) (_qc 4 2)) (_qc (-2) 4)) _q6) _q17)) (_qb 35 (_ql (_qo (_qg (_qc (-1) 17)) (_qg (_qa (_qa (_qa (_qa (_qc 2 0) (_qc (-4) 2)) (_qc 2 4)) (_qc (-1) 6)) (_qc (-1) 17))))) (_qh _q15))))) (_qb 42 (_qb 39 (_qb 37 (_qh (_qa _q4 (_qc (-1) 7))) (_qb 38 (_ql (_qo (_qg (_qa (_qa _q4 _q6) (_qc (-2) 7))) (_qg (_qa (_qa _q0 _q4) (_qc (-2) 7))))) _fq)) (_qb 40 _f3 (_qb 41 _fh _f8))) (_qb 45 (_qb 43 _fb (_qb 44 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 16))) (_qg (_qa _q18 (_qk (-17)))))) (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 16))) (_qg (_qa _q13 (_qk (-17)))))))) (_qb 46 (_ql (_qo (_qg (_qa (_qc (-1) 23) (_qk (-9)))) (_qg (_qa _q23 (_qk 8))))) (_qb 47 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 15))) (_qg (_qa _q18 (_qk (-16)))))) (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk 17))) (_qg (_qa _q3 (_qk (-18))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x40e1c14100a58281c160c5e180e485c5c5a345828281422800048564028303838302010104824125018541a08523c26104c1c4a5850104a342e2c3a243e140880012c224c5414401c3c3c463036402a080600004444 0x100c607a81d0000000002018c0f
  (pC 16742 13 0xc53ab7553c89582f33bccee469029106e95c1ef8fc9f44473444120a61d251cba0514c8975de88067e26f62651982f711825347a0534bb9707a03f53cd81844720c994b75be3a8bf69799fda4645401b359cfcc11d1203035111cc3c4629259191501886cb00fe7f402bb989a86a8b641b8882fcc71606acb6212b454d30eaa88820f51730d1fd760054964b649f0a9202c551110b807d47c0c51dec62ac67ea29f0b7aa26b2c42468b7125171ae33785b562b404120a3a322a220306f10e4191cc5673f402795898082414070322a220b4bd0f4c434b60b39f8105f2f13529082414a51825b10065534e4fdad51b98d7002223a90ecf1cc9dc065711a7b67e164e2684a74061089a6e4321c2c4)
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
 0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*D+32*χ+65*d₁+100*d₂-2*(uhd i v r w g)+19*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f1 : 0 <= i + (-1)*b := by clear * - bi; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f8 : 0 <= (-1)*r + e + (2)*((r-e)/2) := by clear * - er; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f15 : 0 <= g + (-32)*(g/32) := by clear * - gd; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f24 : 0 <= (-1)*e + (-1)*u + (8)*((e+u)/8) + (1) := by clear * - tw; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f27 : 0 <= D + (1) := by clear * - tw en eu lo; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f31 : 0 <= xx := by clear * - xn; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f41 : (0 <= (-1)*g + u + D + (-1)*χ \/ 0 <= r + e + w + (-2)*g + (-1)*a + (-1)*z + u + D + (-4)*xx + y0) := by clear * - tie; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f51 : 0 <= (-2)*i + (4)*v + (-2)*r + w + (uhd i v r w g) := by clear * - sg; omega
 have f52 : (0 <= (-1)*(uhd i v r w g) \/ 0 <= (2)*i + (-4)*v + (2)*r + (-1)*w + (-1)*(uhd i v r w g)) := by clear * - sup9; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f55 : 0 <= r + (-1)*g := by clear * - gr; omega
 have f56 : (0 <= r + w + (-2)*g \/ 0 <= i + r + (-2)*g) := by clear * - far; omega
 have f58 : 0 <= i + r + (-1)*w := by clear * - wi; omega
 have f61 : 0 <= (-601)*i + (172)*b + (900)*v + (-318)*k + (-150)*r + (31)*e + (64)*w + (217)*g + (-19)*z + (-118)*D + (-32)*χ + (-65)*d₁ + (-100)*d₂ + (2)*(uhd i v r w g) + (-1) := by clear * - bad; omega
 have f62 : (0 <= (-1)*((e+u)/8) + (1) \/ 0 <= ((e+u)/8) + (-2)) := by clear * - ii; omega
 have f63 : (0 <= (-1)*v \/ 0 <= v + (-1)) := by clear * - ii; omega
 have f64 : (0 <= (-1)*(g/32) + (1) \/ 0 <= (g/32) + (-2)) := by clear * - ii; omega
 have f65 : (0 <= (-1)*((r-e)/2) + (16) \/ 0 <= ((r-e)/2) + (-17)) := by clear * - ii; omega
 have f66 : (0 <= (-1)*xx + (16) \/ 0 <= xx + (-17)) := by clear * - ii; omega
 have f67 : (0 <= (-1)*(χ/2) + (-9) \/ 0 <= (χ/2) + (8)) := by clear * - ii; omega
 have f68 : (0 <= (-1)*((r-e)/2) + (15) \/ 0 <= ((r-e)/2) + (-16)) := by clear * - ii; omega
 have f69 : (0 <= (-1)*k + (17) \/ 0 <= k + (-18)) := by clear * - ii; omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf D))))) (.branch 18 (.branch 15 (.branch 13 (.leaf χ) (.branch 14 (.leaf xx) (.leaf y0))) (.branch 16 (.leaf d₁) (.branch 17 (.leaf d₂) (.leaf (uhd i v r w g))))) (.branch 21 (.branch 19 (.leaf ((r-e)/2)) (.branch 20 (.leaf (g/32)) (.leaf (z/32)))) (.branch 22 (.leaf (((g-z)/32)/2)) (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f4,⟨f6,f7⟩⟩⟩,⟨⟨f8,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩,⟨⟨⟨f18,⟨f20,f21⟩⟩,⟨f22,⟨f24,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩,⟨⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f40,f41⟩⟩⟩,⟨⟨f45,⟨f47,f48⟩⟩,⟨f51,⟨f52,f53⟩⟩⟩⟩,⟨⟨⟨f55,⟨f56,f58⟩⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,⟨f65,f66⟩⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩
end FR9x341B
namespace FR9x341L
open ugQ
private def tbl : Lean.RArray Formula := (_qb 38 (_qb 19 (_qb 9 (_qb 4 (_qb 2 (_qb 1 _fC _fz) (_qb 3 _fD (_qh _q2))) (_qb 6 (_qb 5 _f7 (_qh _q5)) (_qb 7 _fa (_qb 8 _fi _fw)))) (_qb 14 (_qb 11 (_qb 10 _f2 _fE) (_qb 12 _fF (_qb 13 (_qh (_qa _q7 (_qc (-32) 19))) _fr))) (_qb 16 (_qb 15 (_qh (_qa _q9 (_qc (-32) 20))) _fs) (_qb 17 _fc (_qb 18 _f6 _f4))))) (_qb 28 (_qb 23 (_qb 21 (_qb 20 (_qh (_qa (_qa _q5 _q10) (_qc (-8) 22))) _fl) (_qb 22 (_qh (_qa (_qa (_qa (_qc 2 5) _q10) _q11) (_qc (-8) 22))) _ff)) (_qb 25 (_qb 24 _fu _ft) (_qb 26 _fo (_qb 27 _fv _fg)))) (_qb 33 (_qb 30 (_qb 29 (_qh _q14) _fn) (_qb 31 _fx (_qb 32 _fA _fj))) (_qb 35 (_qb 34 (_qh (_qa _q13 (_qc (-2) 24))) _f0) (_qb 36 _f5 (_qb 37 _f1 _fm)))))) (_qb 57 (_qb 47 (_qb 42 (_qb 40 (_qb 39 _fB _fk) (_qb 41 _fy (_qh _q17))) (_qb 44 (_qb 43 (_qh (_qa (_qa (_qa (_qa (_qc (-2) 0) (_qc 4 2)) (_qc (-2) 4)) _q6) _q17)) (_ql (_qo (_qg (_qc (-1) 17)) (_qg (_qa (_qa (_qa (_qa (_qc 2 0) (_qc (-4) 2)) (_qc 2 4)) (_qc (-1) 6)) (_qc (-1) 17)))))) (_qb 45 (_qh _q15) (_qb 46 (_ql (_qo (_qg (_qc (-1) 13)) (_qo (_qg (_qa (_qc (-1) 7) _q13)) (_qo (_qg (_qa (_qc (-1) 13) (_qc 2 24))) (_qg (_qa (_qa (_qc (-1) 12) (_qc (-1) 13)) (_qk (-1)))))))) (_qh (_qa (_qa (_qa _q4 _q6) (_qc (-2) 7)) (_qc (-1) 8))))))) (_qb 52 (_qb 49 (_qb 48 (_qh (_qa (_qa (_qa (_qc (-1) 4) (_qc (-1) 6)) (_qc 2 7)) _q8)) (_qh (_qa (_qa (_qa (_qa (_qa (_qc 5 0) (_qc 4 4)) (_qc (-2) 5)) (_qc (-5) 6)) (_qc 4 7)) (_qk 2)))) (_qb 50 (_ql (_qo (_qg (_qa _q4 (_qc (-1) 7))) (_qg (_qa (_qa (_qa _q0 (_qc (-4) 2)) (_qc 2 4)) (_qc (-1) 6))))) (_qb 51 (_ql (_qo (_qg (_qa _q4 (_qc (-1) 7))) (_qo (_qg (_qc (-1) 2)) (_qg (_qa _q8 (_qk (-1))))))) _f3))) (_qb 54 (_qb 53 (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 5))) (_qg (_qa _q22 (_qk (-6)))))) _fb) (_qb 55 (_ql (_qo (_qg (_qc (-1) 21)) (_qg (_qa _q21 (_qk (-1)))))) (_qb 56 (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 10))) (_qg (_qa _q22 (_qk (-11)))))) (_ql (_qo (_qg (_qa (_qc (-1) 19) (_qk 2))) (_qg (_qa _q19 (_qk (-3))))))))))) (_qb 66 (_qb 61 (_qb 59 (_qb 58 _fh (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 3))) (_qg (_qa _q22 (_qk (-4))))))) (_qb 60 _f9 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 12))) (_qg (_qa _q18 (_qk (-13)))))))) (_qb 63 (_qb 62 (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 4))) (_qg (_qa _q22 (_qk (-5)))))) (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 11))) (_qg (_qa _q18 (_qk (-12))))))) (_qb 64 (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 6))) (_qg (_qa _q13 (_qk (-7)))))) (_qb 65 (_ql (_qo (_qg (_qa (_qc (-1) 23) (_qk (-3)))) (_qg (_qa _q23 (_qk 2))))) (_ql (_qo (_qg (_qa (_qc (-1) 24) (_qk 3))) (_qg (_qa _q24 (_qk (-4)))))))))) (_qb 71 (_qb 68 (_qb 67 _fp (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 10))) (_qg (_qa _q18 (_qk (-11))))))) (_qb 69 _f8 (_qb 70 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 13))) (_qg (_qa _q18 (_qk (-14)))))) (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 15))) (_qg (_qa _q18 (_qk (-16))))))))) (_qb 73 (_qb 72 (_ql (_qo (_qg (_qa (_qc (-1) 18) (_qk 16))) (_qg (_qa _q18 (_qk (-17)))))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 2))) (_qg (_qa _q22 (_qk (-3))))))) (_qb 74 (_ql (_qo (_qg (_qa (_qc (-1) 13) (_qk 16))) (_qg (_qa _q13 (_qk (-17)))))) (_qb 75 (_ql (_qo (_qg (_qa (_qc (-1) 23) (_qk (-9)))) (_qg (_qa _q23 (_qk 8))))) (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk 17))) (_qg (_qa _q3 (_qk (-18)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x80230c965c94349280115420488c1856800314261056802108061862801800563442582c140a142c34360c120854801e80221428005418545890185c24228010501e403200601064488e488a2c2a08565c8460821036345a5c8018443838344858722c4628241444801780358034282c303c8033303e1010803234405832803180302826802f802e205e802d802c802b802a8029802880270c228026487880254c70106280241c1a0864144e1c5c04023040800c28328007802048864452347e801f383a801224163c580412801d3c308004801c0c24801b80018002084e0404801a8019800d800520641c4a800e587a800a5874801680068015801480131c1820140008586e100e487c0000800f2c2c2c2e14762828800b0888140c800944564034304480084c6a8000244c5868105c 0x806a0004404944f05066905d0329c4b000000001c1db47f0000000012269c4b0482e8054432800107076c105226d869000000002019bc310000000006118403000000000a069011000000002019bc59000000000a3b905d00000415ce2e944f0a03f508601abc31000000002c3dc87d028ee4044c2e8051000002194000841300001115e01abc590a8db31ae810a44d00000000201abc31000000000432800100000e0ed820a44d000000000444944f0184a201c2028051000000000e2e944f0806731adc1db041000000002a36d01f000000000432944f00001114dc1db04100002100c609a823000003094403840500000000222bc0350000100d54198c2500000000082e8c2505066b0b42018c1300001115de2cac2d000000004404944f000000001419ac2d00000000201aa833000000000e0da05f00000905d0329c4b00000000000084130000131adc1db04100000905d00a9c4b000000000808985d000000001e18ac2d00001407ea10c457000000000000880900000100c609a82300000000222bbc5900000000120ba06500000000280fd42100000000120ba0150000000002018c13000000001c1db041
  (pS 43 (pC 20838 10 0x101d49a019425d22c2c995625c680b205cf3dd58933ed8ecb062aa1b6bcc24ba03fcf800af178847471a2a88269080258bc9d48bab0b4b0324eed508ec2ec1788122c798d2e415415ae808f5a057c38005f8ba5033ad91d50348a4ecd8ac60de4ba34a58dcf59c589c42826a480258bc9d48bab0b0b0324e83087b2c1eeaa3b2947809f9f800678bc405f331bba3ba2bdec8ad76e44ee063128d3393e80fe4280df77b9b5e6f01526dc6d4812da44798f8f06e3405a53cf9723d5c011e2c6e215441a485732d65615ad41cb29381bbb5423b0bb103ba34066a561da8330afc11b6d017f3f2001de2fe6408793750a185ccb595856b4072ca4e06e8c90348a4a4762b183792e8d296373d671627244) (pS 35 (pS 57 (pC 4449 1 0x2ee5743a9206d52f859bbd2cd8dcf859789) (pS 34 (pC 16743 16 0x5d7db1fd1550db5e649a03fcf800af178847471b72fa432a0153589798497407f9f0015e2e004f46b76a847615b0e5132504595661415525f809f9f800678b8201bdac6b52113a54d21a1ed8652af0bea495113185055493e027e7e0019e2e0806f6b1ad41aba44d04ec3301e2883302fc11b8079fb38b1220da6914f5d6cc232a1385687c4124c8b2d89511cd80296e78cd1265d0de8b75a0324c2bf3d1cba84596b2aa92986c5373c6689488a33e8061287eec4dc094aad017ef501bf0e4003bc5c980de664448226e8be60edb257826526727c602fe7f000df17604757f6e04393916a322806235b2a92a1b9eb38b19a35a175f6c13fa8f92947809f9f800678bc405f331bea4ad115985055493e027e7e0019e2e0806f6b1ad41a9be21dd2c6daa17da81e0ad4753f99f0f008f163441bcd229ece9c4e15a1f1d904de45014641bad957856dcfecf8cd1af5106459501c9ac492a1b9eb38b19a35d174437af1788f92947809f9f800678bc405f331a83524e08e6acc282aa4bf013f3f000cf1704037b58d6aa978c741376c65d3c51403302c0423700f3f6716245534d60f5cb19409c2b454a4d3648230ac50c6c006826bd24a76e7ace2c668d7a5d10ff777e4a4de027e7e0019e2f1017ccc68ad291c331e00ee9815e42b6501fe7f0c0cf6002bc5f700ceafb4033baae02b73e6921014641baf4bc93702da03fcf9023cfc009e8d6ed508ec2b61cf2b88e222b3720aa81f33c04fcfc0033c5f94077671ad48e51d21f12b0c2fab88e222b3720aa81f2fc04fcfc0033c5f94077671ad41a3be21dd2c6daa17da81e0ad4753f99f0f008f16345e7120f05aaa7df08f6a6e78cd12799f61b32dd8d6d3c18cd316a75a5bf13898436e847b1adc29e74225b855a994938e473464eb6bff186259b66e517973e80fd9c4ad1c617f855a8236c34731ada78319a62d4eacb7e27130065d0de8b6d580c930afcd0f882ef34782de95130d8a01e7c5c9eceb346a420f2f3583d9d389c2bd3c3b1b0e20393555254373d67163346ba323a645b48ec4c559e0391f14c1b516173fd9838bcd64) (pC 16759 7 0x41270d90b053693ad537589540b566cf9823a24bb42372a22cdde90c40745415b700fd9fa015d1625a95b24c8b2d892561dacf19a2734289856456d1b2026cab203002dd9762cacff195c4b2237118276037ca9155b46e5752231c66c4bf0808ee2b305c167858acbb1d498cecc232c278204a23e8058f659c4cf0b2d15c46358c830b2925211c8756c3642c14da424eb54dd625502f59b3e608e892ee0b756da8884b6a969da213840fb4591c03f67c174de9b12d505bb15a7ac212c99562592b1867858c88))) (pC 16743 17 0x722d00ca12da558973202c14d45c7bcfd1c7895d7db1fd1550db5e649a03fcf800af178847471b72fa43400a9ab2aabcc24ca03fcf800af170027a35bb5423b0ad8728992822cab30a0aa92fc04fcfc0033c5c100ded635a9089d2a690d0f6c3295785f524a8898c282aa49f013f3f000cf1704037b58d6a0d5d22682761980f14419817e08dc03cfd9c589106d348a7aeb66119509c2b43e209264596c4a88e6c014b73c668932e86f45bad0192615f9ea28cfa0184a1fbb1370252ab405fbd406fc39000ef1726037999112089ba2f983b6c95e099499c9f180bf9fc0037c5d811d5fdb810e4e45a8c8a0188d6caa4a86e7ace2c668d685d7db04fea3e4a51e027e7e0019e2f1017ccc6fa92b445661415524f809f9f800678b8201bdac6b506a6f88774b1b6a85f6a0782b51d4fe67c3c023c58d106f348a7b3a71385687c76322d68104d554950dcf59c58cd1af51072499165b124a61b10dcf19a2520c8b2a0393589254373d67163346ba223b005edb4abc912e6405829a8b4f79fa38f12ba21bd78bc47c94a3c04fcfc0033c5e202f998d41a92704735661415525f809f9f800678b8201bdac6b554bc63a09bb632e9e28a0198160211b8079fb38b122a9a6b07ae58ca04e15a2a5269b2411856286360034135e9253b73d67163346bd2e887fbbbf2526f013f3f000cf17880be663456948e198f00774c0af215b280ff3f86067b0015e2fb806757da019dd570b969217100a9aaabcc24ba03fcf800af170027a35bb5423b0ad873ca471115985055495e027e7e0019e2e0806f6b1ad48e51d21f12b0c2fab9c6d44425b54b4ed109c204730567a3807f9f174bf3625a83477c43ba58db542fb503c15a8ea7f33e1e011e2c68bce241e0b554fbe11ed4dcf19a24f33ec3665bb1ada78319a62d4eb4b7e2713086dd08f635b853ce844b70ab5329271c8e68c9d6620df0b36cdca2c7973e80fd9c4ad1c617f855a8236c34731ada78319a62d4eacb7e271300d0f865d0de8b6d580c930afc83cbcd60f674e270af4f0ec72ef34782de95130d8a01e7c5c9eceb346a41c9bd8014641baf4f0a9b9fd9f19a35d11191d848d53b131c912d46640763f7ad678564)))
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
 0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*D+32*χ+65*d₁+100*d₂-2*(uhd i v r w g)+19*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f1 : 0 <= i + (-1)*b := by clear * - bi; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f5 : 0 <= e := by clear * - en; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f8 : 0 <= (-1)*r + e + (2)*((r-e)/2) := by clear * - er; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f15 : 0 <= g + (-32)*(g/32) := by clear * - gd; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f17 : 0 <= z + (-32)*(z/32) := by clear * - zd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f23 : 0 <= e + u + (-8)*((e+u)/8) := by clear * - tw; omega
 have f24 : 0 <= (-1)*e + (-1)*u + (8)*((e+u)/8) + (1) := by clear * - tw; omega
 have f25 : 0 <= (2)*e + u + D + (-8)*((e+u)/8) := by clear * - tw en eu lo; omega
 have f26 : 0 <= (-2)*e + (-1)*u + D + (8)*((e+u)/8) + (2) := by clear * - tw en eu lo; omega
 have f27 : 0 <= D + (1) := by clear * - tw en eu lo; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f29 : 0 <= (2)*e + (2)*u + d₂ + (-16)*((e+u)/8) := by clear * - pay2; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f33 : 0 <= y0 := by clear * - yn; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f38 : 0 <= xx + (-2)*(xx/2) := by clear * - xn; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f41 : (0 <= (-1)*g + u + D + (-1)*χ \/ 0 <= r + e + w + (-2)*g + (-1)*a + (-1)*z + u + D + (-4)*xx + y0) := by clear * - tie; omega
 have f42 : (0 <= (-1)*r + (-1)*e + (-1)*w + (2)*g + a + z + (-1)*u + (-1)*D + (4)*xx + (-1)*y0 \/ 0 <= (-1)*r + (-1)*e + (-1)*w + g + a + z + (-1)*χ + (4)*xx + (-1)*y0) := by clear * - tie; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f49 : 0 <= (-1)*i + e := by clear * - no gp; omega
 have f50 : 0 <= (uhd i v r w g) := by clear * - sn; omega
 have f51 : 0 <= (-2)*i + (4)*v + (-2)*r + w + (uhd i v r w g) := by clear * - sg; omega
 have f52 : (0 <= (-1)*(uhd i v r w g) \/ 0 <= (2)*i + (-4)*v + (2)*r + (-1)*w + (-1)*(uhd i v r w g)) := by clear * - sup9; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f54 : (0 <= (-1)*xx \/ (0 <= (-1)*g + xx \/ (0 <= (-1)*xx + (2)*(xx/2) \/ 0 <= (-1)*χ + (-1)*xx + (-1)))) := by clear * - odd xn; omega
 have f55 : 0 <= r + w + (-2)*g + (-1)*a := by clear * - wm; omega
 have f56 : 0 <= (-1)*r + (-1)*w + (2)*g + a := by clear * - wm; omega
 have f57 : 0 <= (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - wp; omega
 have f58 : (0 <= r + (-1)*g \/ 0 <= i + (-4)*v + (2)*r + (-1)*w) := by clear * - wv; omega
 have f59 : (0 <= r + (-1)*g \/ (0 <= (-1)*v \/ 0 <= a + (-1))) := by clear * - va iv vn ii; omega
 have f61 : 0 <= (-601)*i + (172)*b + (900)*v + (-318)*k + (-150)*r + (31)*e + (64)*w + (217)*g + (-19)*z + (-118)*D + (-32)*χ + (-65)*d₁ + (-100)*d₂ + (2)*(uhd i v r w g) + (-1) := by clear * - bad; omega
 have f62 : (0 <= (-1)*((e+u)/8) + (5) \/ 0 <= ((e+u)/8) + (-6)) := by clear * - ii; omega
 have f63 : (0 <= (-1)*(g/32) + (1) \/ 0 <= (g/32) + (-2)) := by clear * - ii; omega
 have f64 : (0 <= (-1)*(((g-z)/32)/2) \/ 0 <= (((g-z)/32)/2) + (-1)) := by clear * - ii; omega
 have f65 : (0 <= (-1)*((e+u)/8) + (10) \/ 0 <= ((e+u)/8) + (-11)) := by clear * - ii; omega
 have f66 : (0 <= (-1)*(g/32) + (2) \/ 0 <= (g/32) + (-3)) := by clear * - ii; omega
 have f67 : (0 <= (-1)*((e+u)/8) + (1) \/ 0 <= ((e+u)/8) + (-2)) := by clear * - ii; omega
 have f68 : (0 <= (-1)*((e+u)/8) + (3) \/ 0 <= ((e+u)/8) + (-4)) := by clear * - ii; omega
 have f69 : (0 <= (-1)*e \/ 0 <= e + (-1)) := by clear * - ii; omega
 have f70 : (0 <= (-1)*((r-e)/2) + (12) \/ 0 <= ((r-e)/2) + (-13)) := by clear * - ii; omega
 have f71 : (0 <= (-1)*((e+u)/8) + (4) \/ 0 <= ((e+u)/8) + (-5)) := by clear * - ii; omega
 have f72 : (0 <= (-1)*((r-e)/2) + (11) \/ 0 <= ((r-e)/2) + (-12)) := by clear * - ii; omega
 have f73 : (0 <= (-1)*xx + (6) \/ 0 <= xx + (-7)) := by clear * - ii; omega
 have f74 : (0 <= (-1)*(χ/2) + (-3) \/ 0 <= (χ/2) + (2)) := by clear * - ii; omega
 have f75 : (0 <= (-1)*(xx/2) + (3) \/ 0 <= (xx/2) + (-4)) := by clear * - ii; omega
 have f76 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f77 : (0 <= (-1)*((r-e)/2) + (10) \/ 0 <= ((r-e)/2) + (-11)) := by clear * - ii; omega
 have f78 : (0 <= (-1)*v \/ 0 <= v + (-1)) := by clear * - ii; omega
 have f79 : (0 <= (-1)*((r-e)/2) + (13) \/ 0 <= ((r-e)/2) + (-14)) := by clear * - ii; omega
 have f80 : (0 <= (-1)*((r-e)/2) + (15) \/ 0 <= ((r-e)/2) + (-16)) := by clear * - ii; omega
 have f81 : (0 <= (-1)*((r-e)/2) + (16) \/ 0 <= ((r-e)/2) + (-17)) := by clear * - ii; omega
 have f82 : (0 <= (-1)*((e+u)/8) + (2) \/ 0 <= ((e+u)/8) + (-3)) := by clear * - ii; omega
 have f83 : (0 <= (-1)*xx + (16) \/ 0 <= xx + (-17)) := by clear * - ii; omega
 have f84 : (0 <= (-1)*(χ/2) + (-9) \/ 0 <= (χ/2) + (8)) := by clear * - ii; omega
 have f85 : (0 <= (-1)*k + (17) \/ 0 <= k + (-18)) := by clear * - ii; omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 10 (.leaf z) (.branch 11 (.leaf u) (.leaf D))))) (.branch 18 (.branch 15 (.branch 13 (.leaf χ) (.branch 14 (.leaf xx) (.leaf y0))) (.branch 16 (.leaf d₁) (.branch 17 (.leaf d₂) (.leaf (uhd i v r w g))))) (.branch 21 (.branch 19 (.leaf ((r-e)/2)) (.branch 20 (.leaf (g/32)) (.leaf (z/32)))) (.branch 23 (.branch 22 (.leaf (((g-z)/32)/2)) (.leaf ((e+u)/8))) (.branch 24 (.leaf (χ/2)) (.leaf (xx/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f18⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,⟨f30,f32⟩⟩⟩⟩,⟨⟨⟨f33,f34⟩,⟨f35,⟨f36,f37⟩⟩⟩,⟨⟨f38,f40⟩,⟨f41,⟨f42,f45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f47,f48⟩,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,⟨f54,f55⟩⟩⟩⟩,⟨⟨⟨f56,f57⟩,⟨f58,⟨f59,f61⟩⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩⟩,⟨⟨⟨⟨f67,f68⟩,⟨f69,f70⟩⟩,⟨⟨f71,f72⟩,⟨f73,⟨f74,f75⟩⟩⟩⟩,⟨⟨⟨f76,f77⟩,⟨f78,⟨f79,f80⟩⟩⟩,⟨⟨f81,f82⟩,⟨f83,⟨f84,f85⟩⟩⟩⟩⟩⟩⟩
end FR9x341L
namespace FR9x341T
open ugQ
private def tbl : Lean.RArray Formula := (_qb 49 (_qb 24 (_qb 12 (_qb 6 (_qb 3 (_qb 1 _fC (_qb 2 _fz _fD)) (_qb 4 (_qh _q2) (_qb 5 _f7 _fa))) (_qb 9 (_qb 7 (_qh (_qa (_qa _q4 (_qc (-1) 5)) (_qc (-2) 19))) (_qb 8 (_qh (_qa (_qa (_qc (-1) 4) _q5) (_qc 2 19))) (_qh _q19))) (_qb 10 _f2 (_qb 11 _fE _fF)))) (_qb 18 (_qb 15 (_qb 13 (_qh (_qa _q7 (_qc (-32) 20))) (_qb 14 (_qh (_qa (_qc (-1) 7) (_qc 32 20))) (_qh (_qa _q9 (_qc (-32) 21))))) (_qb 16 (_qh (_qa (_qc (-1) 9) (_qc 32 21))) (_qb 17 (_qh (_qa (_qa _q20 (_qc (-1) 21)) (_qc (-2) 22))) (_qh (_qa (_qa (_qa (_qc (-1) 20) _q21) (_qc 2 22)) (_qk 1)))))) (_qb 21 (_qb 19 _f6 (_qb 20 _f4 (_qh (_qa (_qa _q16 (_qc (-2) 21)) (_qc (-2) 22))))) (_qb 22 (_qh (_qa _q17 (_qk 2))) (_qb 23 (_qh _q14) (_qh (_qa (_qa _q0 _q4) (_qc (-2) 14)))))))) (_qb 36 (_qb 30 (_qb 27 (_qb 25 (_qh (_qa (_qc (-1) 15) (_qk 1))) (_qb 26 (_qh (_qa _q13 (_qc (-2) 23))) (_qh (_qa (_qc (-1) 13) (_qc 2 23))))) (_qb 28 (_qh (_qa (_qa _q13 _q14) (_qk 1))) (_qb 29 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-1) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q13) (_qc (-4) 14)) _q15)) (_qg (_qa (_qa (_qa _q7 (_qc (-1) 10)) (_qc (-1) 12)) _q13)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qc (-1) 7) _q10) _q12) (_qc (-1) 13))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q6) (_qc (-2) 7)) (_qc (-1) 8)) (_qc (-1) 9)) _q10) _q12) (_qc (-4) 14)) _q15))))))) (_qb 33 (_qb 31 _fm (_qb 32 _fB _fk)) (_qb 34 _fy (_qb 35 (_qh _q18) (_qh (_qa (_qa (_qa (_qa (_qc (-2) 0) (_qc 4 2)) (_qc (-2) 4)) _q6) _q18)))))) (_qb 42 (_qb 39 (_qb 37 (_ql (_qo (_qg (_qc (-1) 18)) (_qg (_qa (_qa (_qa (_qa (_qc 2 0) (_qc (-4) 2)) (_qc 2 4)) (_qc (-1) 6)) (_qc (-1) 18))))) (_qb 38 (_qh _q16) (_qh (_qa (_qa _q3 (_qc (-1) 4)) _q6)))) (_qb 40 (_qh (_qa (_qa (_qc (-1) 3) _q4) (_qc (-1) 6))) (_qb 41 (_qh (_qa (_qa (_qa _q0 _q4) (_qc (-1) 7)) _q12)) _fe))) (_qb 45 (_qb 43 (_qh _q10) (_qb 44 (_qh (_qc (-1) 10)) (_ql (_qo (_qg (_qa (_qa (_qa (_qa _q4 _q6) (_qc (-2) 7)) (_qc (-1) 8)) _q11)) (_qg (_qa (_qa (_qa _q0 _q4) (_qc (-2) 7)) (_qc 2 11))))))) (_qb 47 (_qb 46 (_qh (_qa _q12 (_qc (-2) 24))) (_qh (_qa (_qa (_qc (-1) 11) (_qc 2 24)) (_qk 1)))) (_qb 48 (_qh (_qa (_qa _q5 _q11) (_qc (-8) 25))) (_qh (_qa (_qa (_qa (_qc (-1) 5) (_qc (-1) 11)) (_qc 8 25)) (_qk 1))))))))) (_qb 73 (_qb 61 (_qb 55 (_qb 52 (_qb 50 (_qh (_qa _q25 (_qc (-2) 26))) (_qb 51 (_qh (_qa (_qa (_qc (-1) 25) (_qc 2 26)) (_qk 1))) (_qh (_qa (_qa (_qc 2 5) _q17) (_qc (-16) 26))))) (_qb 53 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-601) 0) (_qc 172 1)) (_qc 900 2)) (_qc (-318) 3)) (_qc (-150) 4)) (_qc 31 5)) (_qc 64 6)) (_qc 217 7)) (_qc (-19) 9)) (_qc (-118) 12)) (_qc (-32) 13)) (_qc (-65) 16)) (_qc (-100) 17)) (_qc 2 18)) (_qk (-1)))) (_qb 54 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 1))) (_qg (_qa _q26 (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 1))) (_qg (_qa _q20 (_qk (-2))))))))) (_qb 58 (_qb 56 (_ql (_qo (_qg (_qc (-1) 22)) (_qg (_qa _q22 (_qk (-1)))))) (_qb 57 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 3))) (_qg (_qa _q26 (_qk (-4)))))) (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 2))) (_qg (_qa _q20 (_qk (-3)))))))) (_qb 59 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 5))) (_qg (_qa _q26 (_qk (-6)))))) (_qb 60 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 3))) (_qg (_qa _q20 (_qk (-4)))))) _fh)))) (_qb 67 (_qb 64 (_qb 62 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 7))) (_qg (_qa _q26 (_qk (-8)))))) (_qb 63 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 4))) (_qg (_qa _q20 (_qk (-5)))))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 2))) (_qg (_qa _q22 (_qk (-3)))))))) (_qb 65 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 9))) (_qg (_qa _q26 (_qk (-10)))))) (_qb 66 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 11))) (_qg (_qa _q26 (_qk (-12)))))) (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 6))) (_qg (_qa _q20 (_qk (-7))))))))) (_qb 70 (_qb 68 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 13))) (_qg (_qa _q26 (_qk (-14)))))) (_qb 69 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 7))) (_qg (_qa _q20 (_qk (-8)))))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 3))) (_qg (_qa _q22 (_qk (-4)))))))) (_qb 71 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 15))) (_qg (_qa _q26 (_qk (-16)))))) (_qb 72 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 8))) (_qg (_qa _q20 (_qk (-9)))))) (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 17))) (_qg (_qa _q26 (_qk (-18))))))))))) (_qb 85 (_qb 79 (_qb 76 (_qb 74 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 9))) (_qg (_qa _q20 (_qk (-10)))))) (_qb 75 (_ql (_qo (_qg (_qc (-1) 19)) (_qg (_qa _q19 (_qk (-1)))))) (_ql (_qo (_qg (_qc (-1) 0)) (_qg (_qa _q0 (_qk (-1)))))))) (_qb 77 _f8 (_qb 78 (_ql (_qo (_qg (_qa (_qc (-1) 19) (_qk 7))) (_qg (_qa _q19 (_qk (-8)))))) (_ql (_qo (_qg (_qc (-1) 26)) (_qg (_qa _q26 (_qk (-1))))))))) (_qb 82 (_qb 80 (_ql (_qo (_qg (_qa (_qc (-1) 14) (_qk 8))) (_qg (_qa _q14 (_qk (-9)))))) (_qb 81 (_ql (_qo (_qg (_qc (-1) 14)) (_qg (_qa _q14 (_qk (-1)))))) _fp)) (_qb 83 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 5))) (_qg (_qa _q20 (_qk (-6)))))) (_qb 84 (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk (-1)))) (_qg _q3))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 4))) (_qg (_qa _q22 (_qk (-5)))))))))) (_qb 91 (_qb 88 (_qb 86 (_ql (_qo (_qg (_qa (_qc (-1) 14) (_qk 1))) (_qg (_qa _q14 (_qk (-2)))))) (_qb 87 (_ql (_qo (_qg (_qa (_qc (-1) 3) (_qk 2))) (_qg (_qa _q3 (_qk (-3)))))) _fb)) (_qb 89 (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 19))) (_qg (_qa _q26 (_qk (-20)))))) (_qb 90 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 10))) (_qg (_qa _q20 (_qk (-11)))))) (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 21))) (_qg (_qa _q26 (_qk (-22))))))))) (_qb 94 (_qb 92 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 11))) (_qg (_qa _q20 (_qk (-12)))))) (_qb 93 (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 5))) (_qg (_qa _q22 (_qk (-6)))))) (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 23))) (_qg (_qa _q26 (_qk (-24)))))))) (_qb 96 (_qb 95 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 12))) (_qg (_qa _q20 (_qk (-13)))))) (_ql (_qo (_qg (_qa (_qc (-1) 26) (_qk 25))) (_qg (_qa _q26 (_qk (-26))))))) (_qb 97 (_ql (_qo (_qg (_qa (_qc (-1) 20) (_qk 13))) (_qg (_qa _q20 (_qk (-14)))))) (_ql (_qo (_qg (_qa (_qc (-1) 22) (_qk 6))) (_qg (_qa _q22 (_qk (-7)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x8016802380178030801d800e802558c268be50bc68ba68b450b268b010244cae002e1c3a80058021100e00020c121052800a1046005880208010442a6866404a50c058b850b68029184c80094844102e501a2014389e104c14404c10140c541e800c1c1a0404801400081c58689c4c9a0096100c800010586462803a58a80ca68039686a801330500c4c803880378036084080350c4e305a0cac803480335ca2801e1c18803228248031605c800d38aa184e04020808285434386874242400006890508e688c68865084688204126880507c687a58226870802f802e802d802c506c1c3c2c602856303a2c58802b802a50a4802880270898588a587880268003802480225092587e50724848801f801c801b3436801a8019801850888015800280075076586e80128011800f2416140a800b80084c948001800664648004 0x162fe05d0b946a15d212d41f00000000343ae465000000003435d06d000000003435e46500000000100ab4390005e20242018c1300000706d828b43900001a1c7232d06d00000000100a9c3d000000003232d06d098225036233c029000000002424885302882b184e0c8043020b2611c6278405000000003230e8650992ae284a05900f0000000000178809000013044429800100000d0cce0db03b0000121244298001000000002608940d00000a155212d41f00000000264ab8a100806304c826940d0000051056309c1900000611c6278405000007064000880900000a15d212d41f000000000a20ac6103836c14542ab439000000001e18b82d00000411c627841300000706d62ce05d000012126233c04b00000000142ab43900000000062784130189a00044048413000000000a05900f000000000e0db03b000013254a05900d00000b164a30e05d00000000440484130383251848078043000000000e0db051000000002233c04b000000000a05900d000000002a11a43f0000000004298001000000001212d41f0b0472126233c02900000100c609904d00000e0bda1bb05b000000001a1bb05b00000000120bd41f0000000002018c130000000000008809000012126233c029000000002233c029
  (pS 44 (pC 16742 3 0x316e60c4e3d24d846c9f292af7ec706db61cef159374c668962dcc189c5b7a49bf1ee092af7cbf15698374e165e25d12f847a595cc3cbc2482c3a7164784c8) (pS 36 (pC 20839 23 0x104be44cab66cc270a8737630f859425cd8366d59e98a17eaca81b09f722518b793159e9c811d2c4a088dc80c64624750b3d3b03f44c95c8ad61605f4c270b20822362920b5891d40cf4e26898eb1102c2c0be984e16312415831d858a4111ad002c8c48ea167a7607e8988ad154c2c0be984e1619044694b4153123a819e9c4d13094a22d0510f0b02fa8138582416ac53a19d2d4bfea77a23e264b527f25a33d389a26745330b02fa61385807e4111954504cc48ea067a71344be4a8b50b02fa613857a45d3063b0af082238a0d48c48ea167a7607e897612ca61605f4a270ae882231b8014c48ea067a71344b978c2c0be904e15c30f2c18ec2b7208888721f08ec0e9d305a25b1483b25752e1c3368d9b3a1e18935a897c22eacae61e1198057dad2d69a2e124be117565730f08cc02bed696b4d17093a38) (pS 53 (pC 4455 8 0x76ea59e8f28124824ba7e47f0e2523bd4ec53d1a130c4e71e5019699a9e386011f4e2003ba24c3139c5d6f49b08f4684246455b6095b4c5a71448d72df9db26cf7e54918ab4af00ff4e0ba6f9b125df8d4c3790948c55b463c15974f9bb25b0ea78c3139c5d4530cda3a1e509266e0b8ba7d47f4411d1b381d9769b29baba6599d6616683b754d72dc346e8124cdc15974fa8fc4c18d9896) (pS 74 (pS 28 (pC 12641 1 0x42866d9a7a4e29d087607132d339128c642b16e38015f4ef6850e89) (pS 29 (pC 16759 25 0x18cd7ea6dbe6cac241807bd9d130b731eac066d30a4198b061d85a85d02ee4e4c54019f00fda705d37a6c4c95c8ad51229661641740bb14939b53006899b4fe697d36263ac440a8914b30b18920ac18761629740bad390550067c03f69c174de9b13115a2a9448a5985865d02e94b4e6a4c01a266d3f9a5f4d8984a512ca2452cc2c116acb061d857e5d02e74e5654019f00fda705d37a6c4d24e8a651229661601740b954539993006899b4fe697d3625f2545a448a59857a45d3061d8578c506a45747bd956cc3baab59b4c2bb096528910b30ae91b8014ae8f7b2ad987755633698572f14486598570c3cb061d856e10d747bd956c24761aa934c2b621640f9a6a879563daa671a0270b4c87376307c2fee99edaf5b67c3142d95036152d4dc03f69d9019d47807e331aaa6b723998a944f807ed3fa02fd9325722b5448a5985905535b1fd49f9b5328a666d3fa057b263ac440a8914b30b18920ac1876162954d6b473055289f00fda7f405fb2622b45528914b30b0caa6b4bfa5bf3526514ccda7f40af64c25289651229661608b565830ec2bf2a9ace8e6b2a513e01fb4fe80bf64d24e8a65122966160154d657f517e664ca2999b4fe815ec97c9516912296615e9174c187615e154d71473d2944f807ed3fa02fd92ec2594a2442cc2ba2a9ac6fee3e4a4ca2999b4fe815ec972f14486598570c3cb061d856e55351ac73795289f00fda7f405fb25b14bf7a87d35c63785a2a0) (pC 4449 1 0x214336c2349e846be119876f4b4e4b93a773b968d))) (pS 54 (pC 4455 6 0x322b008fb7a5cd219ded08d612d6e9c0dcc668d7ecf3011ac9322de4241bcd3af2705a5d38823a25fbdd36d35f32a45ae10ec09ecf8277455b463c1d5634c2a135132ac1354ce334d0270b595475614d36f684430d09266e0acba7104744cc5804430d091980560da4ba7a07e8938) (pC 12647 32 0x16015cfd59587963b0188b99e9c4019d131dae6c18ec2e15806335cc340a22300ff4e2006f44e046628ac879402889c03fd3f2033c189beb00c471586ad60311333d388033a26f22312c643ca2d60311533d3f205f831374b5ac6c18ec2dc58061b58c340a22300ff4e2006f44db436284c879402889c03fd3f2033c189b4b00c1709869060311333d388033a26ca0b11890f284180c454cf4fc817e0c4d810662c18ec2d45806e4c4340a22300ff4e2006f44c95c8ad4879402889c03fd3f2033c18990b00d8da86a480c44ccf4e200ce898eb110290f28920311533d3f205f831318920ac18ec2c55806b414340a22300ff4e2006f44c4568aa4879402889c03fd3f2033c18986b00d2d4869680c44ccf4e200ce8984a512c90f285a0311533d3f205f8313045ab2c18ec2bf58067564340a22300ff4e2006f44d24e8a64879402889c03fd3f2033c18980b00ca92645a28264c43ad733d388033a25f2545a21e51140622a67a7e40bf0625e9174c18ec2bc287e9279cf14937117c232f1c3b52b7adf9d38523a2776f53bd13dc524dc459ce940d9d792fc03fd382e9be6c4e2a1b4f304f654bd48f8dba2a31eabd67a615009a368186671827e2fce95ba2a31b967a7840af24d6551d66c3c7b01928967db9c4cb4ce44a3190ac5b8c009fa748cbf1624e1d84b2921e500a22300ff4fc80cf0625d06456011f6f4b9a5938d095b74e06e63346eedea77a27b1a49b88bc1c94981b3af26133d3f9a5f9b131b84369e609eca9653e36e8a8c7aaf19e985426a2655826a99c669a04e16b2a8eac9b7a7b1a521b839311733d3f9a5f9b13319b0f1ec064b1a2c1f6e28c65c52b32f245b90cf4fc71624e1cbc7d4b3d1e5300311533d3f205f87125d9e619de9ebcfab2b0f2e0e4c474cf4fe697e6c4f89769aedba6599966166bc7d535cb70d1ba600622e67a7d40be6ce0c6cc4b3861e5831d856e))))))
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
 0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*D+32*χ+65*d₁+100*d₂-2*(uhd i v r w g)+19*z := by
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
 have mdshift:=mid.shift
 have mdthree:=mid.three
 have mdlarge:=mid.large
 have sup9:uhd i v r w g<=0 \/ uhd i v r w g<=2*r-w+2*i-4*v:=by
  unfold uhd
  split <;> omega
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii; omega
 have f1 : 0 <= i + (-1)*b := by clear * - bi; omega
 have f2 : 0 <= b := by clear * - bn; omega
 have f3 : 0 <= v := by clear * - vn; omega
 have f4 : 0 <= (-1)*i + (-1)*v + (1) := by clear * - iv; omega
 have f6 : 0 <= (-1)*e + (1) := by clear * - eu; omega
 have f7 : 0 <= r + (-1)*e + (-2)*((r-e)/2) := by clear * - er; omega
 have f8 : 0 <= (-1)*r + e + (2)*((r-e)/2) := by clear * - er; omega
 have f10 : 0 <= ((r-e)/2) := by clear * - rn er en eu; omega
 have f12 : 0 <= (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so; omega
 have f13 : 0 <= a := by clear * - an; omega
 have f14 : 0 <= z := by clear * - zn; omega
 have f15 : 0 <= g + (-32)*(g/32) := by clear * - gd; omega
 have f16 : 0 <= (-1)*g + (32)*(g/32) := by clear * - gd; omega
 have f17 : 0 <= z + (-32)*(z/32) := by clear * - zd; omega
 have f18 : 0 <= (-1)*z + (32)*(z/32) := by clear * - zd; omega
 have f19 : 0 <= (g/32) + (-1)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - gd zd; omega
 have f20 : 0 <= (-1)*(g/32) + (z/32) + (2)*(((g-z)/32)/2) + (1) := by clear * - gd zd; omega
 have f21 : 0 <= k + (-1)*r + w + z + (-1)*u := by clear * - ord; omega
 have f22 : 0 <= (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord; omega
 have f28 : 0 <= d₁ + (-2)*(z/32) + (-2)*(((g-z)/32)/2) := by clear * - pay1 zd; omega
 have f30 : 0 <= d₂ + (2) := by clear * - pay2 tw; omega
 have f31 : 0 <= xx := by clear * - xn; omega
 have f32 : 0 <= i + r + (-2)*xx := by clear * - xu; omega
 have f34 : 0 <= (-1)*y0 + (1) := by clear * - yu; omega
 have f35 : 0 <= χ + (-2)*(χ/2) := by clear * - xe; omega
 have f36 : 0 <= (-1)*χ + (2)*(χ/2) := by clear * - xe; omega
 have f37 : 0 <= χ + xx + (1) := by clear * - xl; omega
 have f40 : (0 <= r + e + w + (-1)*g + (-1)*a + (-1)*z + χ + (-4)*xx + y0 \/ 0 <= g + (-1)*u + (-1)*D + χ) := by clear * - tie; omega
 have f41 : (0 <= (-1)*g + u + D + (-1)*χ \/ 0 <= r + e + w + (-2)*g + (-1)*a + (-1)*z + u + D + (-4)*xx + y0) := by clear * - tie; omega
 have f45 : 0 <= g + (-32) := by clear * - ge gd; omega
 have f47 : 0 <= (-1)*z := by clear * - zz; omega
 have f48 : 0 <= (-1)*v + e := by clear * - ve iv ii vn eu en; omega
 have f49 : 0 <= (-1)*i + e := by clear * - no gp; omega
 have f50 : 0 <= (uhd i v r w g) := by clear * - sn; omega
 have f51 : 0 <= (-2)*i + (4)*v + (-2)*r + w + (uhd i v r w g) := by clear * - sg; omega
 have f52 : (0 <= (-1)*(uhd i v r w g) \/ 0 <= (2)*i + (-4)*v + (2)*r + (-1)*w + (-1)*(uhd i v r w g)) := by clear * - sup9; omega
 have f53 : 0 <= d₁ := by clear * - pay1 zz gd ge; omega
 have f55 : 0 <= k + (-1)*r + w := by clear * - kn; omega
 have f56 : 0 <= (-1)*k + r + (-1)*w := by clear * - kn; omega
 have f57 : 0 <= i + r + (-1)*g + D := by clear * - lg; omega
 have f58 : (0 <= (-1)*v \/ 0 <= r + (-2)) := by clear * - vr iv vn ii; omega
 have f59 : 0 <= u := by clear * - un; omega
 have f60 : 0 <= (-1)*u := by clear * - un; omega
 have f62 : (0 <= r + w + (-2)*g + (-1)*a + n \/ 0 <= i + r + (-2)*g + (2)*n) := by clear * - nv; omega
 have f63 : 0 <= D + (-2)*(n/2) := by clear * - nd1; omega
 have f65 : 0 <= (-1)*n + (2)*(n/2) + (1) := by clear * - nd1; omega
 have f66 : 0 <= e + n + (-8)*((n+e)/8) := by clear * - near1; omega
 have f67 : 0 <= (-1)*e + (-1)*n + (8)*((n+e)/8) + (1) := by clear * - near1; omega
 have f68 : 0 <= ((n+e)/8) + (-2)*(((n+e)/8)/2) := by clear * - near1; omega
 have f69 : 0 <= (-1)*((n+e)/8) + (2)*(((n+e)/8)/2) + (1) := by clear * - near1; omega
 have f70 : 0 <= (2)*e + d₂ + (-16)*(((n+e)/8)/2) := by clear * - near2; omega
 have f73 : 0 <= (-601)*i + (172)*b + (900)*v + (-318)*k + (-150)*r + (31)*e + (64)*w + (217)*g + (-19)*z + (-118)*D + (-32)*χ + (-65)*d₁ + (-100)*d₂ + (2)*(uhd i v r w g) + (-1) := by clear * - bad; omega
 have f74 : (0 <= (-1)*(((n+e)/8)/2) + (1) \/ 0 <= (((n+e)/8)/2) + (-2)) := by clear * - ii; omega
 have f75 : (0 <= (-1)*(g/32) + (1) \/ 0 <= (g/32) + (-2)) := by clear * - ii; omega
 have f76 : (0 <= (-1)*(((g-z)/32)/2) \/ 0 <= (((g-z)/32)/2) + (-1)) := by clear * - ii; omega
 have f78 : (0 <= (-1)*(((n+e)/8)/2) + (3) \/ 0 <= (((n+e)/8)/2) + (-4)) := by clear * - ii; omega
 have f79 : (0 <= (-1)*(g/32) + (2) \/ 0 <= (g/32) + (-3)) := by clear * - ii; omega
 have f80 : (0 <= (-1)*(((n+e)/8)/2) + (5) \/ 0 <= (((n+e)/8)/2) + (-6)) := by clear * - ii; omega
 have f81 : (0 <= (-1)*(g/32) + (3) \/ 0 <= (g/32) + (-4)) := by clear * - ii; omega
 have f82 : (0 <= (-1)*(((g-z)/32)/2) + (1) \/ 0 <= (((g-z)/32)/2) + (-2)) := by clear * - ii; omega
 have f83 : (0 <= (-1)*(((n+e)/8)/2) + (7) \/ 0 <= (((n+e)/8)/2) + (-8)) := by clear * - ii; omega
 have f84 : (0 <= (-1)*(g/32) + (4) \/ 0 <= (g/32) + (-5)) := by clear * - ii; omega
 have f85 : (0 <= (-1)*(((g-z)/32)/2) + (2) \/ 0 <= (((g-z)/32)/2) + (-3)) := by clear * - ii; omega
 have f86 : (0 <= (-1)*(((n+e)/8)/2) + (9) \/ 0 <= (((n+e)/8)/2) + (-10)) := by clear * - ii; omega
 have f87 : (0 <= (-1)*(((n+e)/8)/2) + (11) \/ 0 <= (((n+e)/8)/2) + (-12)) := by clear * - ii; omega
 have f88 : (0 <= (-1)*(g/32) + (6) \/ 0 <= (g/32) + (-7)) := by clear * - ii; omega
 have f89 : (0 <= (-1)*(((n+e)/8)/2) + (13) \/ 0 <= (((n+e)/8)/2) + (-14)) := by clear * - ii; omega
 have f90 : (0 <= (-1)*(g/32) + (7) \/ 0 <= (g/32) + (-8)) := by clear * - ii; omega
 have f91 : (0 <= (-1)*(((g-z)/32)/2) + (3) \/ 0 <= (((g-z)/32)/2) + (-4)) := by clear * - ii; omega
 have f92 : (0 <= (-1)*(((n+e)/8)/2) + (15) \/ 0 <= (((n+e)/8)/2) + (-16)) := by clear * - ii; omega
 have f93 : (0 <= (-1)*(g/32) + (8) \/ 0 <= (g/32) + (-9)) := by clear * - ii; omega
 have f94 : (0 <= (-1)*(((n+e)/8)/2) + (17) \/ 0 <= (((n+e)/8)/2) + (-18)) := by clear * - ii; omega
 have f95 : (0 <= (-1)*(g/32) + (9) \/ 0 <= (g/32) + (-10)) := by clear * - ii; omega
 have f96 : (0 <= (-1)*((r-e)/2) \/ 0 <= ((r-e)/2) + (-1)) := by clear * - ii; omega
 have f97 : (0 <= (-1)*i \/ 0 <= i + (-1)) := by clear * - ii; omega
 have f98 : (0 <= (-1)*v \/ 0 <= v + (-1)) := by clear * - ii; omega
 have f99 : (0 <= (-1)*((r-e)/2) + (7) \/ 0 <= ((r-e)/2) + (-8)) := by clear * - ii; omega
 have f100 : (0 <= (-1)*(((n+e)/8)/2) \/ 0 <= (((n+e)/8)/2) + (-1)) := by clear * - ii; omega
 have f102 : (0 <= (-1)*xx + (8) \/ 0 <= xx + (-9)) := by clear * - ii; omega
 have f103 : (0 <= (-1)*xx \/ 0 <= xx + (-1)) := by clear * - ii; omega
 have f104 : (0 <= (-1)*(χ/2) + (-1) \/ 0 <= (χ/2)) := by clear * - ii; omega
 have f105 : (0 <= (-1)*(g/32) + (5) \/ 0 <= (g/32) + (-6)) := by clear * - ii; omega
 have f107 : (0 <= (-1)*k + (-1) \/ 0 <= k) := by clear * - ii; omega
 have f108 : (0 <= (-1)*(((g-z)/32)/2) + (4) \/ 0 <= (((g-z)/32)/2) + (-5)) := by clear * - ii; omega
 have f109 : (0 <= (-1)*xx + (1) \/ 0 <= xx + (-2)) := by clear * - ii; omega
 have f110 : (0 <= (-1)*k + (2) \/ 0 <= k + (-3)) := by clear * - ii; omega
 have f111 : (0 <= (-1)*((r-e)/2) + (1) \/ 0 <= ((r-e)/2) + (-2)) := by clear * - ii; omega
 have f112 : (0 <= (-1)*(((n+e)/8)/2) + (19) \/ 0 <= (((n+e)/8)/2) + (-20)) := by clear * - ii; omega
 have f113 : (0 <= (-1)*(g/32) + (10) \/ 0 <= (g/32) + (-11)) := by clear * - ii; omega
 have f114 : (0 <= (-1)*(((n+e)/8)/2) + (21) \/ 0 <= (((n+e)/8)/2) + (-22)) := by clear * - ii; omega
 have f115 : (0 <= (-1)*(g/32) + (11) \/ 0 <= (g/32) + (-12)) := by clear * - ii; omega
 have f116 : (0 <= (-1)*(((g-z)/32)/2) + (5) \/ 0 <= (((g-z)/32)/2) + (-6)) := by clear * - ii; omega
 have f117 : (0 <= (-1)*(((n+e)/8)/2) + (23) \/ 0 <= (((n+e)/8)/2) + (-24)) := by clear * - ii; omega
 have f118 : (0 <= (-1)*(g/32) + (12) \/ 0 <= (g/32) + (-13)) := by clear * - ii; omega
 have f119 : (0 <= (-1)*(((n+e)/8)/2) + (25) \/ 0 <= (((n+e)/8)/2) + (-26)) := by clear * - ii; omega
 have f120 : (0 <= (-1)*(g/32) + (13) \/ 0 <= (g/32) + (-14)) := by clear * - ii; omega
 have f121 : (0 <= (-1)*(((g-z)/32)/2) + (6) \/ 0 <= (((g-z)/32)/2) + (-7)) := by clear * - ii; omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))))) (.branch 20 (.branch 16 (.branch 14 (.leaf χ) (.branch 15 (.leaf xx) (.leaf y0))) (.branch 18 (.branch 17 (.leaf d₁) (.leaf d₂)) (.branch 19 (.leaf (uhd i v r w g)) (.leaf ((r-e)/2))))) (.branch 23 (.branch 21 (.leaf (g/32)) (.branch 22 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))) (.branch 25 (.branch 24 (.leaf (χ/2)) (.leaf (n/2))) (.branch 26 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2))))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f6⟩⟩⟩,⟨⟨f7,⟨f8,f10⟩⟩,⟨f12,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f28⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩,⟨⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f40,f41⟩⟩⟩,⟨⟨f45,⟨f47,f48⟩⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩,⟨⟨⟨f52,⟨f53,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩,⟨⟨f59,⟨f60,f62⟩⟩,⟨⟨f63,f65⟩,⟨f66,f67⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f68,⟨f69,f70⟩⟩,⟨f73,⟨f74,f75⟩⟩⟩,⟨⟨f76,⟨f78,f79⟩⟩,⟨f80,⟨f81,f82⟩⟩⟩⟩,⟨⟨⟨f83,⟨f84,f85⟩⟩,⟨f86,⟨f87,f88⟩⟩⟩,⟨⟨f89,⟨f90,f91⟩⟩,⟨f92,⟨f93,f94⟩⟩⟩⟩⟩,⟨⟨⟨⟨f95,⟨f96,f97⟩⟩,⟨f98,⟨f99,f100⟩⟩⟩,⟨⟨f102,⟨f103,f104⟩⟩,⟨f105,⟨f107,f108⟩⟩⟩⟩,⟨⟨⟨f109,⟨f110,f111⟩⟩,⟨f112,⟨f113,f114⟩⟩⟩,⟨⟨f115,⟨f116,f117⟩⟩,⟨⟨f118,f119⟩,⟨f120,f121⟩⟩⟩⟩⟩⟩⟩
end FR9x341T
theorem flatRow9x341 (ft:Frame 5 0 i b v k r e w g a z u n D)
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
 0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*D+32*χ+65*d₁+100*d₂-2*(uhd i v r w g)+19*z := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact FR9x341A.row ft tw nd no pol src mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help0:=FR9x341T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact FR9x341B.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact FR9x341L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 . exact help0 kn lg vr un np nv0
 . exact FR9x341L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
namespace F78A
open ugQ
private def tbl : Lean.RArray Formula := (.branch 33 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.mulL (-2) (.var 18)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL 3 (.var 0)) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL 2 (.var 3))) (.neg (.var 6))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9)))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-32) (.var 19))))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.mulL 32 (.var 19))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-32) (.var 20))))) (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL 32 (.var 20)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 19) (.neg (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 19))) (.var 20)) (.mulL 2 (.var 21))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 13) (.mulL (-2) (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.neg (.var 4))) (.var 6)) (.var 9)) (.neg (.var 10)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))) (.neg (.var 9))) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-2) (.var 25)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.mulL 2 (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 25)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 10)) (.mulL (-8) (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 10))) (.mulL 8 (.var 22))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 5)) (.mulL 2 (.var 10))) (.var 14)) (.mulL (-16) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL 2 (.var 6))) (.mulL (-2) (.var 7))) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.mulL 2 (.var 3)) (.neg (.var 4))) (.mulL 2 (.var 6))))))) (.branch 31 (.leaf (.le (.num 0) (.var 16))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 16))))) (.leaf (.le (.num 0) (.var 17))))))))) (.branch 49 (.branch 41 (.branch 37 (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 17))))) (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 23)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL 2 (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 16)))))) (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 24))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 16))) (.mulL 2 (.var 24)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 7)) (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 16)) (.mulL 2 (.var 24)))) (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 15))) (.neg (.var 16)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.mulL 2 (.var 7))) (.var 8)) (.var 9)) (.neg (.var 10))) (.neg (.var 12))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.both (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.var 7)) (.var 8)) (.var 9)) (.neg (.var 15))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))))))) (.branch 45 (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 10)) (.var 12)) (.mulL (-4) (.var 16))) (.var 17))) (.both (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.var 10)) (.var 12)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17)))))) (.branch 44 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.neg (.var 7)))))) (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.neg (.var 6))))) (.leaf (.alt (.le (.num 0) (.var 6)) (.le (.num 0) (.add (.var 3) (.var 6)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.neg (.var 6))))))))) (.branch 57 (.branch 53 (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.var 6)) (.le (.num 0) (.add (.add (.num (-1)) (.var 3)) (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.neg (.var 4))) (.var 6)) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))) (.var 12)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.alt (.le (.num 0) (.add (.num (-1)) (.var 0))) (.le (.num 0) (.add (.num (-2)) (.var 8)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.var 0)) (.neg (.var 2)))))))) (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.alt (.le (.num 0) (.add (.num (-2)) (.var 4))) (.alt (.le (.num 0) (.neg (.var 6))) (.alt (.le (.num 0) (.add (.num (-2)) (.var 6))) (.le (.num 0) (.add (.num 1) (.neg (.var 3))))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.add (.num (-1)) (.var 3)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.add (.num (-2)) (.mulL 2 (.var 3))) (.neg (.var 4))) (.mulL 2 (.var 6)))))))) (.branch 56 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-120) (.var 0))) (.mulL 99 (.var 1))) (.mulL 41 (.var 2))) (.mulL (-14) (.var 3))) (.mulL (-20) (.var 4))) (.mulL 18 (.var 5))) (.mulL 27 (.var 6))) (.mulL 7 (.var 7))) (.mulL (-20) (.var 8))) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-232) (.var 13))) (.mulL (-6) (.var 14))) (.neg (.var 15))) (.mulL (-80) (.var 16))) (.mulL 20 (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 13)))) (.le (.num 0) (.var 13))))))) (.branch 61 (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 21)))) (.le (.num 0) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 14)))) (.le (.num 0) (.var 14))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 22)))) (.le (.num 0) (.var 22)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.num (-1)) (.var 5))))))) (.branch 63 (.branch 62 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 18)))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 23)))) (.le (.num 0) (.var 23))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 22)))) (.le (.num 0) (.add (.num (-5)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 18)))) (.le (.num 0) (.add (.num (-8)) (.var 18))))))))))))
private theorem cert (c : Int.Internal.Linear.Context) (h : present c tbl) : False :=
 sumFalse c tbl (.step 56 (.step 57 (.sum 17 6 0x200e48070042b200a2004c081e) (.sum 17 5 0x100724038200a01044081a)) (.step 40 (.step 50 (.step 58 (.step 59 (.sum 19 18 0x2c03b74070010dc041901c2c00848140849e0f0181c11036160582e068500c03816140280802834042e002) (.step 42 (.step 52 (.step 47 (.step 57 (.sum 19 20 0x800e5d01c004370b864110bc06168b82c00854140a00c0e0301b0a82c4004c04080080f030162702404029740103000) (.sum 20 17 0x30076a0072240700086e050680b8641485e0a85a18058008540a050030380482c50028050221081231802)) (.sum 19 18 0x3a0380086e150c850178c02c00854140a00c0e0301b01032020602a0b0080d03816020141a02170010a000)) (.step 60 (.step 57 (.sum 19 20 0x800e5d01c0043708868170c806168b82c00854140a00c0e0301b0a82c4004c04080080f03016270240402974010b800) (.sum 20 18 0x507830076a0072240700086e148680b8640a85a18058008540a050030380482c5002805022108123180214800)) (.step 61 (.sum 13 4 0x83d204902080c) (.sum 19 18 0x1383d14878e80e0021b844340b864030b460160042a0a05006070180d854160101a0602c4e03974010b800)))) (.step 52 (.step 47 (.step 57 (.sum 19 20 0x800e5d01c004370b864110bc06168b82c00854150a00c0e0301b0a82c4004c04080080f030162702404029740103000) (.sum 20 17 0x30076a0072240700086e050680b8641485e0a85a18058008540a850030380482c50028050221081231802)) (.sum 19 18 0x3a0380086e150c850178c02c00854150a00c0e0301b01032020602a0b0080d03816020141a02170010a000)) (.step 60 (.step 57 (.sum 19 20 0x800e5d01c0043708868170c806168b82c00854150a00c0e0301b0a82c4004c04080080f03016270240402974010b800) (.sum 20 18 0x507830076a0072240700086e148680b8640a85a18058008540a850030380482c5002805022108123180214800)) (.step 61 (.sum 13 4 0x83d204902080c) (.sum 19 18 0x1383d14878e80e0021b844340b864030b460160042a0a85006070180d854160101a0602c4e03974010b800)))))) (.step 47 (.step 42 (.sum 19 16 0x60e9d01c004370b864110bc06168c02c00854140a02a0b0080d030162702404029740103000) (.sum 19 16 0x60e9d01c004370b864110bc06168c02c00854150a02a0b0080d030162702404029740103000)) (.sum 23 19 0x901d2b803800606e0eb0c83b61788b82c07685000c0900061080681900d0300ed05801806800c0c02a81601501413002113c01075000))) (.step 29 (.step 58 (.step 59 (.sum 19 20 0xa00edd01c004370085601090281093c1e0203a06070400d8081901030140582a068600c07816020141202070032a002) (.step 42 (.step 60 (.step 57 (.sum 19 23 0x1001cba0380086e130c804158042a0905002084100f0581d030380c06c040c808180982c4004c04080080f0c0180f02c1202070032a002) (.sum 24 22 0x338781c007601007496007200206e02e86405005800205402885000084000103e01403a01c03800d82a1d00282e002403402201701c01381801481602e8120b1802)) (.step 61 (.sum 13 4 0x83d204902080c) (.step 57 (.sum 22 23 0x5f07a0d21e1400729101c00286e0d0160028540c81401f83a03c0e01e0360e60c8398300d20b0a00260140800501e07e0601c0160be03803808034018db802) (.sum 24 22 0x5f07a19807600d8748a007200206e02b86404b05802785000204800084201303a01983800b82a1d002828002403102201401c01381801481602f80e0b1802001000)))) (.step 60 (.step 57 (.sum 19 23 0x1001cba0380086e130c804158042a0985002084100f0581d030380c06c040c808180982c4004c04080080f0c0180f02c1202070032a002) (.sum 24 22 0x338781c007601007496007200206e02e86405005800205402a85000084000103e01403a01c03800d82a1d00282e002403402201701c01381801481602e8120b1802)) (.step 61 (.sum 13 4 0x83d204902080c) (.step 57 (.sum 22 23 0x5f07a0d21e1400729101c00286e0d0160028540d21401f83a03c0e01e0360e60c8398300d20b0a00260140800501e07e0601c0160be03803808034018db802) (.sum 24 22 0x5f07a19807600d8748a007200206e02b86404b05802785000204800084201303a01983800b82a1d002828002403102201401c01381801481602f80e0b1802001000)))))) (.step 51 (.step 42 (.step 59 (.sum 21 20 0xa003b0301d3a00e00206e16c3309815804090280424f01e0680e85006c04032020180a00b054034420180a40b00405008014b1802) (.step 57 (.sum 21 22 0x180e900072e80380081b85b0cc260641402b008150480a0040420801e0f80e8080640403013016200098080400401e2100c05205802028b1802) (.step 60 (.sum 21 20 0x203c1001d8100e880072c80380081b85b0cc2e0641202b008150500a04203a0201c0880b080050040222100c05205802028b1802) (.step 62 (.sum 22 19 0x21807c03c1d24407000a1b83506602e190068544201210c0460c81082003e0300e80682c0240683e0180520582d00c052020e3002) (.sum 21 19 0x101f0080f00c074e80380081b85b0cc280641302b0a0140040884203a020190100c0500580201a2100c05205802028b1802))))) (.step 59 (.sum 21 20 0xa003b0301d3a00e00206e16c3309815804090280424f01e0680e85006c04032020180a00b054034420180a40b00405008014b1802) (.step 57 (.sum 21 22 0x180e900072e80380081b85b0cc260641402b0081504c0a0040420801e0f80e8080640403013016200098080400401e2100c05205802028b1802) (.step 60 (.sum 21 20 0x203c1001d8100e880072c80380081b85b0cc2e0641202b008150540a04203a0201c0880b080050040222100c05205802028b1802) (.step 62 (.sum 22 19 0x25307c0301d1d00700081b82f8660221900885607e150048504301212984610c1080482c086068430180520583f00c2c600801000) (.sum 21 19 0x101f0080f00c074e80380081b85b0cc280641302b0a0140040884203a020190100c0500580201a2100c05205802028b1802)))))) (.step 51 (.step 57 (.sum 19 20 0x60e8801cba0380086e140c804158482800848020840e0f0581d0902c2004c02080040f0c0180f02c1202070032a002) (.step 59 (.sum 19 20 0xa00ec0c1d3a0380086e010ac0212050212783c04074280d8081901030140582a068600c07816020141202070032a002) (.step 52 (.sum 26 22 0x1f001db1a007200181b80ed86801d419808286406c8160076850001812000184200900e00b003402060a85700284d800900f2022026c07000181800aa0580ed8120130020227802) (.sum 12 3 0x868866806)))) (.sum 19 17 0x3074e80e0021b860330a064010ac24140042401042070782c0e848160081a0f02c1202070032a002)))) (.step 58 (.step 59 (.sum 24 20 0xb2c07657007000606e1170580768500060480018420ed83a0240381ad8360828320828301dc02c16b81a00181802a81617000a04c008227802075000) (.step 42 (.step 60 (.step 57 (.sum 21 22 0x1f0f100072e80380081b8350c8350580102a052140270844e03c0901d0300e03006c1682c400130100800803c138180a40b0760496300401000) (.sum 24 20 0x2a0781600760100748b007200106e01706404b85800105401405001603801702a0e802837002402a02201b81c00701602801200d00805c002014000)) (.step 61 (.sum 13 4 0x83d204902080c) (.step 47 (.sum 19 18 0x983d09878100edd01c004370b8640d0bc60160042a0a050150740c0e0281b0982c0702c26039700103800) (.sum 19 16 0x100edd01c004370b864130bc60160042a0a050150740c0e0281b0982c0702c1a02170010a000)))) (.step 60 (.step 57 (.sum 21 22 0x1f0f100072e80380081b8350c8350580102a05a140270844e03c0901d0300e03006c1682c400130100800803c138180a40b0760496300401000) (.sum 24 20 0x2a0781600760100748b007200106e01706404b85800105401505001603801702a0e802837002402a02201b81c00701602801200d00805c002014000)) (.step 61 (.sum 13 4 0x83d204902080c) (.step 47 (.sum 19 18 0x983d09878100edd01c004370b8640d0bc60160042a0a850150740c0e0281b0982c0702c26039700103800) (.sum 19 16 0x100edd01c004370b864130bc60160042a0a850150740c0e0281b0982c0702c1a02170010a000)))))) (.step 47 (.step 42 (.sum 19 16 0x60e9d01c004370b8640d0bc60160042a0a050160742a0b0080d038161202404029700103800) (.sum 19 16 0x60e9d01c004370b8640d0bc60160042a0a850160742a0b0080d038161202404029700103800)) (.sum 23 18 0x1203a57007000c0dc20a19038c2f1170580ed0a001812000c2107c03a0ed05801806800c0c02a81601501413002113c01075000))))) (.step 63 (.step 62 (.sum 19 18 0x2783e74070010dc281681c2c280484f08c28108181c0603602064040c0040d0a0180702c2403034042e002) (.sum 13 3 0x21fa0f8844)) (.step 57 (.step 52 (.step 64 (.sum 20 22 0x10080c0072740700086e078680785a008510a8422a03c030380803601032010300202c60026030200301e0a8180481606008038062d002) (.step 65 (.step 48 (.sum 22 24 0xd4209280800101b88b8680ce1808b85a014158040511501095003c0600e00b0360200c8080300940aba0028e800981d022074078540180260581a81012a02182802) (.sum 22 23 0x1280800101b87106806a1807105a014158040511501095003c0600e00b0360200c8080300940aba0028e800981d022074078540180260587e00860a0084e000)) (.step 48 (.sum 21 23 0x108208250fc0206e0843005e168200b0108500bc211780f01807018036020190100c3a0051d00260741103a0782f0300e0161080703602813010b8002) (.sum 19 20 0x2a10420203a0380086e180c00c16004288a842540780c0e0281b0103202060040a8540c030161501c2202174010d000)))) (.step 51 (.sum 19 22 0x2003974070010dc1a1a008330985a040b00214454212a03c06070180d80819010304004c04080080f0a8180702c26031700100800) (.step 51 (.sum 12 3 0x868866806) (.sum 19 20 0x10fc801cba0380086e0d0d028198502d0305814084a00f0181c0603602064040c08013008200103c0e05848062e002)))) (.step 58 (.step 59 (.sum 19 19 0x21fa803b74070010dc0e16050212803c06070400d8081901030140582a068500c03816140280402834042e002) (.step 47 (.step 60 (.step 41 (.sum 23 18 0xb83f00a0780c00ed9c01c80083702905e02a0b40ae1600102901605000c0700380a87401425002404204404a07010809063002) (.sum 23 18 0xb83f00a0780c00ed9c01c80083702905e02a0b40ae1600102901405000c0700380a87401425002404204404a07010809063002)) (.step 61 (.sum 13 4 0x83d204902080c) (.sum 22 20 0x541f85007a0a81e2f00720041b80d05e07e160140500180e00c0360080c8020303a00a09002404c0880481c01c0582800e17000807000))) (.sum 22 19 0x1507ebc01c80106e0a01781f858050140060380300d8020320080c0e802824009013022012070070160080280d00817000814000))) (.step 47 (.step 41 (.sum 22 19 0x1707e0181d3700720041b81105e00c1681f858008148160500080a8e80283400901502201a0700601609c0480200a17400806000) (.sum 22 19 0x1707e0181d3700720041b81105e00c1681f858008148140500080a8e80283400901502201a0700601609c0480200a17400806000)) (.sum 22 18 0x541f806074bc01c80106e0a01781f858050140020320080c0e802824009013022012070070160080280d00817000814000))))))) h (by decide +kernel)
theorem row {i b v k r e w g a z u n D d₁ d₂ χ middle:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1) (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<=i \/ 2<=a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\ (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁) (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\ 8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*D+χ+232*d₁+6*d₂+z+20*(2*r-middle) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,_⟩:=ft
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 rw [← mix]
 by_contra! bad
 have f0 : ((0:ℤ) ≤ (i)) := by clear * - ii; omega
 have f1 : ((0:ℤ) ≤ (i) + (-(b))) := by clear * - bi; omega
 have f2 : ((0:ℤ) ≤ (b)) := by clear * - bn; omega
 have f3 : ((0:ℤ) ≤ (v)) := by clear * - vn; omega
 have f4 : ((0:ℤ) ≤ (1:ℤ) + (-(i)) + (-(v))) := by clear * - iv; omega
 have f5 : ((0:ℤ) ≤ (e)) := by clear * - en; omega
 have f6 : ((0:ℤ) ≤ (1:ℤ) + (-(e))) := by clear * - eu; omega
 have f7 : ((0:ℤ) ≤ (r) + (-(e)) + (-2)*(((r-e)/2))) := by clear * - er; omega
 have f8 : ((0:ℤ) ≤ (-(r)) + (e) + (2)*(((r-e)/2))) := by clear * - er; omega
 have f9 : ((0:ℤ) ≤ (r)) := by clear * - rn; omega
 have f10 : ((0:ℤ) ≤ (i) + (k)) := by clear * - ki; omega
 have f11 : ((0:ℤ) ≤ (3)*(i) + (-(b)) + (-4)*(v) + (2)*(k) + (-(w))) := by clear * - so; omega
 have f12 : ((0:ℤ) ≤ (a)) := by clear * - an; omega
 have f13 : ((0:ℤ) ≤ (z)) := by clear * - zn; omega
 have f14 : ((0:ℤ) ≤ (g) + (-32)*((g/32))) := by clear * - gd; omega
 have f15 : ((0:ℤ) ≤ (-(g)) + (32)*((g/32))) := by clear * - gd; omega
 have f16 : ((0:ℤ) ≤ (z) + (-32)*((z/32))) := by clear * - zd; omega
 have f17 : ((0:ℤ) ≤ (-(z)) + (32)*((z/32))) := by clear * - zd; omega
 have f18 : ((0:ℤ) ≤ ((g/32)) + (-((z/32))) + (-2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f19 : ((0:ℤ) ≤ (1:ℤ) + (-((g/32))) + ((z/32)) + (2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f20 : ((0:ℤ) ≤ (d₁) + (-2)*((z/32)) + (-2)*((((g-z)/32)/2))) := by clear * - pay1 gd zd; omega
 have f21 : ((0:ℤ) ≤ (k) + (-(r)) + (w) + (z) + (-(u))) := by clear * - ord; omega
 have f22 : ((0:ℤ) ≤ (-(k)) + (r) + (-(w)) + (-(z)) + (u)) := by clear * - ord; omega
 have f23 : ((0:ℤ) ≤ (u) + (-2)*((u/2))) := by omega
 have f24 : ((0:ℤ) ≤ (1:ℤ) + (-(u)) + (2)*((u/2))) := by omega
 have f25 : ((0:ℤ) ≤ (u) + (D) + (-2)*((u/2))) := by clear * - lo; omega
 have f26 : ((0:ℤ) ≤ (e) + (u) + (-8)*(((e+u)/8))) := by clear * - tw; omega
 have f27 : ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(u)) + (8)*(((e+u)/8))) := by clear * - tw; omega
 have f28 : ((0:ℤ) ≤ (2)*(e) + (2)*(u) + (d₂) + (-16)*(((e+u)/8))) := by clear * - pay2; omega
 have f29 : (((0:ℤ) ≤ (k) + (2)*(w) + (-2)*(g) + (-(a))) ∨ ((0:ℤ) ≤ (2)*(k) + (-(r)) + (2)*(w))) := by have h_ := mid.shift; clear * - h_; omega
 have f30 : ((0:ℤ) ≤ (xx)) := by clear * - xn; omega
 have f31 : ((0:ℤ) ≤ (i) + (r) + (-2)*(xx)) := by clear * - xu; omega
 have f32 : ((0:ℤ) ≤ (y0)) := by clear * - yn; omega
 have f33 : ((0:ℤ) ≤ (1:ℤ) + (-(y0))) := by clear * - yu; omega
 have f34 : ((0:ℤ) ≤ (χ) + (-2)*((χ/2))) := by clear * - xe; omega
 have f35 : ((0:ℤ) ≤ (-(χ)) + (2)*((χ/2))) := by clear * - xe; omega
 have f36 : ((0:ℤ) ≤ (1:ℤ) + (χ) + (xx)) := by clear * - xl; omega
 have f37 : ((0:ℤ) ≤ (xx) + (-2)*((xx/2))) := by omega
 have f38 : ((0:ℤ) ≤ (1:ℤ) + (-(xx)) + (2)*((xx/2))) := by omega
 have f39 : (((0:ℤ) ≤ (-(xx))) ∨ (((0:ℤ) ≤ (-(g)) + (xx)) ∨ (((0:ℤ) ≤ (-(xx)) + (2)*((xx/2))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (-(χ)) + (-(xx)))))) := by clear * - odd xn; by_cases h1 : 0 < xx; swap; { left; omega }; by_cases h2 : xx < g; swap; { right; left; omega }; by_cases h3 : xx % 2 = 1; swap; { right; right; left; omega }; right; right; right; have := odd h1 h2 h3; omega
 have f40 : (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (2)*(g) + (a) + (z) + (-(u)) + (-(D)) + (4)*(xx) + (-(y0))) ∨ (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (g) + (a) + (z) + (-(χ)) + (4)*(xx) + (-(y0))) ∧ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0)))) := by clear * - tie; omega
 have f41 : (((0:ℤ) ≤ (r) + (e) + (w) + (-2)*(g) + (-(a)) + (-(z)) + (u) + (D) + (-4)*(xx) + (y0)) ∨ (((0:ℤ) ≤ (-(g)) + (u) + (D) + (-(χ))) ∧ ((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)))) := by clear * - tie; omega
 have f42 : (((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)) ∨ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0))) := by clear * - tie; omega
 have f43 : ((0:ℤ) ≤ (g)) := by clear * - g0; omega
 have f44 : ((0:ℤ) ≤ (-(g))) := by clear * - g0; omega
 have f45 : ((0:ℤ) ≤ (i) + (r) + (-(w))) := by clear * - wi; omega
 have f46 : (((0:ℤ) ≤ (w)) ∨ ((0:ℤ) ≤ (k) + (w))) := by clear * - zero; omega
 have f47 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-2:ℤ) + (r))) := by clear * - z3 vn iv ii; omega
 have f48 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-(w)))) := by clear * - z3 vn iv ii; omega
 have f49 : (((0:ℤ) ≤ (-(v))) ∨ (((0:ℤ) ≤ (w)) ∨ ((0:ℤ) ≤ (-1:ℤ) + (k) + (w)))) := by clear * - z3 vn iv ii; omega
 have f50 : (((0:ℤ) ≤ (k) + (-(r)) + (w) + (D)) ∨ ((0:ℤ) ≤ (-(k)) + (r) + (-(w)) + (D))) := by clear * - zl; omega
 have f51 : (((0:ℤ) ≤ (-(w))) ∨ (((0:ℤ) ≤ (-1:ℤ) + (i)) ∨ ((0:ℤ) ≤ (-2:ℤ) + (a)))) := by have := pol g0; clear * - this; omega
 have f52 : (((0:ℤ) ≤ (-(e))) ∨ ((0:ℤ) ≤ (-(i)) + (-(v)))) := by have := src g0; clear * - this en eu ii vn; omega
 have f53 : (((0:ℤ) ≤ (-(r))) ∨ (((0:ℤ) ≤ (-2:ℤ) + (r)) ∨ (((0:ℤ) ≤ (-(w))) ∨ (((0:ℤ) ≤ (-2:ℤ) + (w)) ∨ ((0:ℤ) ≤ (1:ℤ) + (-(k))))))) := by have hsm := mid.small g0; clear * - hsm; by_contra! ha; exact hsm (by omega) (by omega)
 have f54 : (((0:ℤ) ≤ (-(v))) ∨ (((0:ℤ) ≤ (-1:ℤ) + (k) + (2)*(w)) ∨ ((0:ℤ) ≤ (-2:ℤ) + (2)*(k) + (-(r)) + (2)*(w)))) := by have hm := mid.three g0; clear * - hm vn iv ii; omega
 have f55 : ((0:ℤ) ≤ (-1:ℤ) + (-120)*(i) + (99)*(b) + (41)*(v) + (-14)*(k) + (-20)*(r) + (18)*(e) + (27)*(w) + (7)*(g) + (-20)*(a) + (-(z)) + (-2)*(D) + (-232)*(d₁) + (-6)*(d₂) + (-(χ)) + (-80)*(xx) + (20)*(y0)) := by clear * - bad; omega
 have f56 : (((0:ℤ) ≤ (-1:ℤ) + (-(d₁))) ∨ ((0:ℤ) ≤ (d₁))) := by omega
 have f57 : (((0:ℤ) ≤ (-1:ℤ) + (-((((g-z)/32)/2)))) ∨ ((0:ℤ) ≤ ((((g-z)/32)/2)))) := by omega
 have f58 : (((0:ℤ) ≤ (-1:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (d₂))) := by omega
 have f59 : (((0:ℤ) ≤ (-1:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (((e+u)/8)))) := by omega
 have f60 : (((0:ℤ) ≤ (-(e))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by omega
 have f61 : (((0:ℤ) ≤ (-1:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (((r-e)/2)))) := by omega
 have f62 : (((0:ℤ) ≤ (-1:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ ((χ/2)))) := by omega
 have f63 : (((0:ℤ) ≤ (-1:ℤ) + (-(χ))) ∨ ((0:ℤ) ≤ (χ))) := by omega
 have f64 : (((0:ℤ) ≤ (4:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (-5:ℤ) + (((e+u)/8)))) := by omega
 have f65 : (((0:ℤ) ≤ (7:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (-8:ℤ) + (((r-e)/2)))) := by omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))))) (.branch 19 (.branch 16 (.branch 14 (.leaf d₁) (.branch 15 (.leaf d₂) (.leaf χ))) (.branch 17 (.leaf xx) (.branch 18 (.leaf y0) (.leaf ((r-e)/2))))) (.branch 22 (.branch 20 (.leaf (g/32)) (.branch 21 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))) (.branch 24 (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))) (.branch 25 (.leaf (xx/2)) (.leaf (u/2))))))) ⟨⟨⟨⟨⟨⟨f0, f1⟩, ⟨f2, f3⟩⟩, ⟨⟨f4, f5⟩, ⟨f6, f7⟩⟩⟩, ⟨⟨⟨f8, f9⟩, ⟨f10, f11⟩⟩, ⟨⟨f12, f13⟩, ⟨f14, f15⟩⟩⟩⟩, ⟨⟨⟨⟨f16, f17⟩, ⟨f18, f19⟩⟩, ⟨⟨f20, f21⟩, ⟨f22, f23⟩⟩⟩, ⟨⟨⟨f24, f25⟩, ⟨f26, f27⟩⟩, ⟨⟨f28, f29⟩, ⟨f30, ⟨f31, f32⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨f33, f34⟩, ⟨f35, f36⟩⟩, ⟨⟨f37, f38⟩, ⟨f39, f40⟩⟩⟩, ⟨⟨⟨f41, f42⟩, ⟨f43, f44⟩⟩, ⟨⟨f45, f46⟩, ⟨f47, f48⟩⟩⟩⟩, ⟨⟨⟨⟨f49, f50⟩, ⟨f51, f52⟩⟩, ⟨⟨f53, f54⟩, ⟨f55, f56⟩⟩⟩, ⟨⟨⟨f57, f58⟩, ⟨f59, f60⟩⟩, ⟨⟨f61, f62⟩, ⟨f63, ⟨f64, f65⟩⟩⟩⟩⟩⟩⟩
end F78A

namespace F78B
open ugQ
private def tbl : Lean.RArray Formula := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.mulL (-2) (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.mulL 2 (.var 18))))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL 3 (.var 0)) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL 2 (.var 3))) (.neg (.var 6))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-32) (.var 19)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.mulL 32 (.var 19))))) (.branch 17 (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-32) (.var 20))))) (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL 32 (.var 20)))))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 19) (.neg (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 19))) (.var 20)) (.mulL 2 (.var 21)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 13) (.mulL (-2) (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.neg (.var 4))) (.var 6)) (.var 9)) (.neg (.var 10))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))) (.neg (.var 9))) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-2) (.var 25)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.mulL 2 (.var 25))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 10)) (.mulL (-8) (.var 22))))))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 10))) (.mulL 8 (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 5)) (.mulL 2 (.var 10))) (.var 14)) (.mulL (-16) (.var 22)))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL 2 (.var 6))) (.mulL (-2) (.var 7))) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.mulL 2 (.var 3)) (.neg (.var 4))) (.mulL 2 (.var 6)))))) (.leaf (.le (.num 0) (.var 16))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 16))))) (.leaf (.le (.num 0) (.var 17)))) (.branch 34 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 17))))) (.branch 35 (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 23))))) (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL 2 (.var 23))))))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 16)))) (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 24)))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 16))) (.mulL 2 (.var 24))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 7)) (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 16)) (.mulL 2 (.var 24)))) (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 15))) (.neg (.var 16)))))))))) (.branch 42 (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.mulL 2 (.var 7))) (.var 8)) (.var 9)) (.neg (.var 10))) (.neg (.var 12))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.both (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.var 7)) (.var 8)) (.var 9)) (.neg (.var 15))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 10)) (.var 12)) (.mulL (-4) (.var 16))) (.var 17))) (.both (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.var 10)) (.var 12)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))) (.branch 44 (.leaf (.le (.num 0) (.add (.num (-32)) (.var 7)))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.neg (.var 9)))) (.leaf (.le (.num 0) (.add (.neg (.var 0)) (.var 5))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-1)) (.var 5))))) (.leaf (.le (.num 0) (.add (.var 11) (.mulL (-2) (.var 26))))))) (.branch 51 (.branch 50 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 11))) (.mulL 2 (.var 26))))) (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 11)) (.mulL (-8) (.var 27)))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.num 7) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27))))) (.branch 53 (.leaf (.le (.num 0) (.add (.var 27) (.mulL (-2) (.var 28))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 27))) (.mulL 2 (.var 28)))))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.var 12) (.mulL (-2) (.var 26)))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 12)))) (.both (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 12)) (.mulL (-8) (.var 29)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 5)) (.neg (.var 12))) (.mulL 8 (.var 29))))))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27)))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 14)) (.mulL (-16) (.var 28)))))))))) (.branch 60 (.branch 59 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.mulL 4 (.var 4)) (.mulL (-5) (.var 7)))) (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))))) (.branch 62 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.neg (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 2 (.var 4))) (.neg (.var 6))))))))) (.branch 68 (.branch 65 (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-120) (.var 0))) (.mulL 99 (.var 1))) (.mulL 41 (.var 2))) (.mulL (-14) (.var 3))) (.mulL (-20) (.var 4))) (.mulL 18 (.var 5))) (.mulL 27 (.var 6))) (.mulL 7 (.var 7))) (.mulL (-20) (.var 8))) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-232) (.var 13))) (.mulL (-6) (.var 14))) (.neg (.var 15))) (.mulL (-80) (.var 16))) (.mulL 20 (.var 17)))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 25)))) (.le (.num 0) (.var 25)))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-12)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 14)))) (.le (.num 0) (.var 14))))))) (.branch 70 (.branch 69 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.num (-1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num (-2)) (.neg (.var 14)))) (.le (.num 0) (.add (.num 1) (.var 14)))))) (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 22)))) (.le (.num 0) (.var 22)))) (.branch 72 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.num (-1)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 23)))) (.le (.num 0) (.var 23)))))))))))
private theorem cert (c : Int.Internal.Linear.Context) (h : present c tbl) : False :=
 sumFalse c tbl (.step 41 (.step 59 (.step 40 (.step 65 (.step 66 (.sum 21 22 0x168108020801403b162158080a402048160212b80f01807018036020157400a3a004c0e8220740f042068580306601614006288023d000c60002) (.step 67 (.step 68 (.step 69 (.step 70 (.sum 21 21 0x14008c0104405021004100088560202900812058084ae03c0601c1000d848059d0028e801303a0881d03c3881a1600c0580580c00cb0002) (.sum 16 6 0x808c088a208208381030100c)) (.sum 21 22 0x1811412088010400a01d8210ac20050010240201083c07824032120180800b3a0051d00260741103a07821034080180f00b0100304c00ca8002)) (.step 69 (.step 70 (.sum 22 23 0x28008c00e2202f8840102000185c03815806852010120568425580f0180382000d8018320060c04982ce800a3a00260740881d01e1c4068568180a405963002) (.sum 16 6 0x808c088a208208381030100c)) (.step 70 (.sum 22 23 0x28008c060228038880be210040800061700e05601a1480404815a1095603c1400d8018320060c04982ce800a3a00260740881d01e1c4068568180a405963002) (.sum 16 6 0x808c0886208208381030100c)))) (.sum 21 22 0x1810c16884008410082004f0ec0785612028008120080840e03c140190a20c049059d0028e801303a0881d03c1101a0200c0540580400cb1002))) (.step 39 (.step 63 (.sum 21 21 0x50082010401401f8080b81785a2842b0a01400409c020480601c0600d85806404030e80147400981d0440e81e0700b0f80204800cb8002) (.sum 21 23 0xb0208041000e07e1803b0481700b0b4108561b0280e8138040900e0400601c0600d87406424030100167400a3a004c0e8220740f0780584c00ca8002)) (.step 39 (.sum 21 20 0x10400a01e93d0ac9e04e010240a01081807018036020190100c3a0051d00260741103a07821034280180700b09003034010b8002) (.step 39 (.step 68 (.sum 21 23 0x3a2201e1040208017c3b00e170210ac2785001024002108180701803615c190900c040059d0028e801303a0881d03c0901a0040c0780584c00ca8002) (.step 69 (.step 71 (.step 63 (.sum 21 21 0x208e28041008200a00fc0405c0bc2d142158500a0020480601c0600d85806404030e80147400981d0440e81e0700b0f80204800cb8002) (.sum 14 9 0x208e222108221f885c21688502100832)) (.sum 21 23 0x7823804100280760842b08014004090080420601c0600d84806424030100167400a3a004c0e8220740f042068100301e016020060480207000ca8002)) (.sum 21 22 0x181140f082010400be1d8070b81085613c28008120010842b832120180800b3a0051d00260741103a07812034008180f00b03a0206900ca8002))) (.step 72 (.sum 21 24 0x1e048008200500ec10856100280801203c08c080420601c0600d84806424030100167400a3a004c0e8220740f042068100301e016020060480207000ca8002) (.sum 13 4 0x848213908883c)))))) (.sum 24 22 0xa0800e107a09507605b85a0a68560140520ae0500b804802e04203c03807803601402a91002891002604882204881e02e01803c01601a00c0aa0083a2002023000)) (.step 40 (.sum 21 23 0x8200500ec3085608028008120300845e03c0601c0600d82806414030080167400a3a004c0e8220740f04206830030160160a0060a80206000cb0002) (.sum 24 22 0xa08002a07a13c07609e05c04b85a1dc85609e0500a804802a04203c03807803601403201403091002891002604882204881e02a0180460160b400c082008398002))) (.step 40 (.sum 24 22 0xa08004c07a12a07405b85a0a68560ae05209a0500b804802e04203c03807803601402a91002891002604882204881e02e01803c01601a00c0aa0083a20020b8000) (.sum 24 22 0xa08004c07a12a07405b85a0a685601405209a0500b804802e04203c03807803601402a91002891002604882204881e02e01803c01601a00c0aa0083a20020b8000))) h (by decide +kernel)
theorem row {i b v k r e w g a z u n D d₁ d₂ χ middle:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1) (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<=i \/ 2<=a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\ (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁) (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\ 8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*D+χ+232*d₁+6*d₂+z+20*(2*r-middle) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,_⟩:=ft
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 rw [← mix]
 by_contra! bad
 have f0 : ((0:ℤ) ≤ (i)) := by clear * - ii; omega
 have f1 : ((0:ℤ) ≤ (i) + (-(b))) := by clear * - bi; omega
 have f2 : ((0:ℤ) ≤ (b)) := by clear * - bn; omega
 have f3 : ((0:ℤ) ≤ (v)) := by clear * - vn; omega
 have f4 : ((0:ℤ) ≤ (1:ℤ) + (-(i)) + (-(v))) := by clear * - iv; omega
 have f5 : ((0:ℤ) ≤ (e)) := by clear * - en; omega
 have f6 : ((0:ℤ) ≤ (1:ℤ) + (-(e))) := by clear * - eu; omega
 have f7 : ((0:ℤ) ≤ (r) + (-(e)) + (-2)*(((r-e)/2))) := by clear * - er; omega
 have f8 : ((0:ℤ) ≤ (-(r)) + (e) + (2)*(((r-e)/2))) := by clear * - er; omega
 have f9 : ((0:ℤ) ≤ (r)) := by clear * - rn; omega
 have f10 : ((0:ℤ) ≤ (i) + (k)) := by clear * - ki; omega
 have f11 : ((0:ℤ) ≤ (3)*(i) + (-(b)) + (-4)*(v) + (2)*(k) + (-(w))) := by clear * - so; omega
 have f12 : ((0:ℤ) ≤ (a)) := by clear * - an; omega
 have f13 : ((0:ℤ) ≤ (z)) := by clear * - zn; omega
 have f14 : ((0:ℤ) ≤ (g) + (-32)*((g/32))) := by clear * - gd; omega
 have f15 : ((0:ℤ) ≤ (-(g)) + (32)*((g/32))) := by clear * - gd; omega
 have f16 : ((0:ℤ) ≤ (z) + (-32)*((z/32))) := by clear * - zd; omega
 have f17 : ((0:ℤ) ≤ (-(z)) + (32)*((z/32))) := by clear * - zd; omega
 have f18 : ((0:ℤ) ≤ ((g/32)) + (-((z/32))) + (-2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f19 : ((0:ℤ) ≤ (1:ℤ) + (-((g/32))) + ((z/32)) + (2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f20 : ((0:ℤ) ≤ (d₁) + (-2)*((z/32)) + (-2)*((((g-z)/32)/2))) := by clear * - pay1 gd zd; omega
 have f21 : ((0:ℤ) ≤ (k) + (-(r)) + (w) + (z) + (-(u))) := by clear * - ord; omega
 have f22 : ((0:ℤ) ≤ (-(k)) + (r) + (-(w)) + (-(z)) + (u)) := by clear * - ord; omega
 have f23 : ((0:ℤ) ≤ (u) + (-2)*((u/2))) := by omega
 have f24 : ((0:ℤ) ≤ (1:ℤ) + (-(u)) + (2)*((u/2))) := by omega
 have f25 : ((0:ℤ) ≤ (u) + (D) + (-2)*((u/2))) := by clear * - lo; omega
 have f26 : ((0:ℤ) ≤ (e) + (u) + (-8)*(((e+u)/8))) := by clear * - tw; omega
 have f27 : ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(u)) + (8)*(((e+u)/8))) := by clear * - tw; omega
 have f28 : ((0:ℤ) ≤ (2)*(e) + (2)*(u) + (d₂) + (-16)*(((e+u)/8))) := by clear * - pay2; omega
 have f29 : (((0:ℤ) ≤ (k) + (2)*(w) + (-2)*(g) + (-(a))) ∨ ((0:ℤ) ≤ (2)*(k) + (-(r)) + (2)*(w))) := by have h_ := mid.shift; clear * - h_; omega
 have f30 : ((0:ℤ) ≤ (xx)) := by clear * - xn; omega
 have f31 : ((0:ℤ) ≤ (i) + (r) + (-2)*(xx)) := by clear * - xu; omega
 have f32 : ((0:ℤ) ≤ (y0)) := by clear * - yn; omega
 have f33 : ((0:ℤ) ≤ (1:ℤ) + (-(y0))) := by clear * - yu; omega
 have f34 : ((0:ℤ) ≤ (χ) + (-2)*((χ/2))) := by clear * - xe; omega
 have f35 : ((0:ℤ) ≤ (-(χ)) + (2)*((χ/2))) := by clear * - xe; omega
 have f36 : ((0:ℤ) ≤ (1:ℤ) + (χ) + (xx)) := by clear * - xl; omega
 have f37 : ((0:ℤ) ≤ (xx) + (-2)*((xx/2))) := by omega
 have f38 : ((0:ℤ) ≤ (1:ℤ) + (-(xx)) + (2)*((xx/2))) := by omega
 have f39 : (((0:ℤ) ≤ (-(xx))) ∨ (((0:ℤ) ≤ (-(g)) + (xx)) ∨ (((0:ℤ) ≤ (-(xx)) + (2)*((xx/2))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (-(χ)) + (-(xx)))))) := by clear * - odd xn; by_cases h1 : 0 < xx; swap; { left; omega }; by_cases h2 : xx < g; swap; { right; left; omega }; by_cases h3 : xx % 2 = 1; swap; { right; right; left; omega }; right; right; right; have := odd h1 h2 h3; omega
 have f40 : (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (2)*(g) + (a) + (z) + (-(u)) + (-(D)) + (4)*(xx) + (-(y0))) ∨ (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (g) + (a) + (z) + (-(χ)) + (4)*(xx) + (-(y0))) ∧ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0)))) := by clear * - tie; omega
 have f41 : (((0:ℤ) ≤ (r) + (e) + (w) + (-2)*(g) + (-(a)) + (-(z)) + (u) + (D) + (-4)*(xx) + (y0)) ∨ (((0:ℤ) ≤ (-(g)) + (u) + (D) + (-(χ))) ∧ ((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)))) := by clear * - tie; omega
 have f42 : (((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)) ∨ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0))) := by clear * - tie; omega
 have f43 : ((0:ℤ) ≤ (-32:ℤ) + (g)) := by clear * - ge gd; omega
 have f44 : ((0:ℤ) ≤ (z)) := by clear * - zz; omega
 have f45 : ((0:ℤ) ≤ (-(z))) := by clear * - zz; omega
 have f46 : ((0:ℤ) ≤ (-(i)) + (e)) := by have := no (by clear * - ge; omega); clear * - this; omega
 have f47 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by clear * - ve vn iv ii; omega
 have f48 : ((0:ℤ) ≤ (n) + (-2)*((n/2))) := by omega
 have f49 : ((0:ℤ) ≤ (1:ℤ) + (-(n)) + (2)*((n/2))) := by omega
 have f50 : ((0:ℤ) ≤ (e) + (n) + (-8)*(((n+e)/8))) := by omega
 have f51 : ((0:ℤ) ≤ (7:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8))) := by omega
 have f52 : ((0:ℤ) ≤ (((n+e)/8)) + (-2)*((((n+e)/8)/2))) := by omega
 have f53 : ((0:ℤ) ≤ (1:ℤ) + (-(((n+e)/8))) + (2)*((((n+e)/8)/2))) := by omega
 have f54 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (D) + (-2)*((n/2)))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (nd hu hn (by omega)).1; omega
 have f55 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ (((0:ℤ) ≤ (-(e)) + (-(D))) ∨ (((0:ℤ) ≤ (2)*(e) + (D) + (-8)*(((D+2*e)/8))) ∧ ((0:ℤ) ≤ (-2)*(e) + (-(D)) + (8)*(((D+2*e)/8)))))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; rcases (nd hu hn (by omega)).2 with h1|h2; { left; omega }; right; omega
 have f56 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).1; omega
 have f57 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (2)*(e) + (d₂) + (-16)*((((n+e)/8)/2)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).2; omega
 have f58 : ((0:ℤ) ≤ (r) + (-(g))) := by clear * - gr; omega
 have f59 : (((0:ℤ) ≤ (r) + (w) + (-2)*(g)) ∨ ((0:ℤ) ≤ (i) + (r) + (-2)*(g))) := by clear * - far; omega
 have f60 : (((0:ℤ) ≤ (4)*(r) + (-5)*(g)) ∨ ((0:ℤ) ≤ (r) + (w) + (-2)*(g))) := by clear * - fd; omega
 have f61 : ((0:ℤ) ≤ (i) + (r) + (-(w))) := by clear * - wi; omega
 have f62 : ((0:ℤ) ≤ (i) + (2)*(r) + (-(w))) := by clear * - wc; omega
 have f63 : (((0:ℤ) ≤ (i) + (r) + (-2)*(g)) ∨ ((0:ℤ) ≤ (r) + (w) + (-2)*(g) + (-(a)))) := by clear * - away; omega
 have f64 : ((0:ℤ) ≤ (-1:ℤ) + (-120)*(i) + (99)*(b) + (41)*(v) + (-14)*(k) + (-20)*(r) + (18)*(e) + (27)*(w) + (7)*(g) + (-20)*(a) + (-(z)) + (-2)*(D) + (-232)*(d₁) + (-6)*(d₂) + (-(χ)) + (-80)*(xx) + (20)*(y0)) := by clear * - bad; omega
 have f65 : (((0:ℤ) ≤ (-1:ℤ) + (-((u/2)))) ∨ ((0:ℤ) ≤ ((u/2)))) := by omega
 have f66 : (((0:ℤ) ≤ (11:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-12:ℤ) + (k))) := by omega
 have f67 : (((0:ℤ) ≤ (-1:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (d₂))) := by omega
 have f68 : (((0:ℤ) ≤ (-(i))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (i))) := by omega
 have f69 : (((0:ℤ) ≤ (-2:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (1:ℤ) + (d₂))) := by omega
 have f70 : (((0:ℤ) ≤ (-1:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (((e+u)/8)))) := by omega
 have f71 : (((0:ℤ) ≤ (-(xx))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (xx))) := by omega
 have f72 : (((0:ℤ) ≤ (-1:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ ((χ/2)))) := by omega
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf z) (.leaf u))) (.branch 13 (.branch 12 (.leaf n) (.leaf D)) (.branch 14 (.leaf d₁) (.leaf d₂))))) (.branch 22 (.branch 18 (.branch 16 (.leaf χ) (.branch 17 (.leaf xx) (.leaf y0))) (.branch 20 (.branch 19 (.leaf ((r-e)/2)) (.leaf (g/32))) (.branch 21 (.leaf (z/32)) (.leaf (((g-z)/32)/2))))) (.branch 26 (.branch 24 (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))) (.branch 25 (.leaf (xx/2)) (.leaf (u/2)))) (.branch 28 (.branch 27 (.leaf (n/2)) (.leaf ((n+e)/8))) (.branch 29 (.leaf (((n+e)/8)/2)) (.leaf ((D+2*e)/8))))))) ⟨⟨⟨⟨⟨⟨f0, f1⟩, ⟨f2, f3⟩⟩, ⟨⟨f4, f5⟩, ⟨f6, ⟨f7, f8⟩⟩⟩⟩, ⟨⟨⟨f9, f10⟩, ⟨f11, f12⟩⟩, ⟨⟨f13, f14⟩, ⟨f15, ⟨f16, f17⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f18, f19⟩, ⟨f20, f21⟩⟩, ⟨⟨f22, f23⟩, ⟨f24, ⟨f25, f26⟩⟩⟩⟩, ⟨⟨⟨f27, f28⟩, ⟨f29, f30⟩⟩, ⟨⟨f31, f32⟩, ⟨f33, ⟨f34, f35⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨f36, f37⟩, ⟨f38, f39⟩⟩, ⟨⟨f40, f41⟩, ⟨f42, ⟨f43, f44⟩⟩⟩⟩, ⟨⟨⟨f45, f46⟩, ⟨f47, f48⟩⟩, ⟨⟨f49, f50⟩, ⟨f51, ⟨f52, f53⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f54, f55⟩, ⟨f56, f57⟩⟩, ⟨⟨f58, f59⟩, ⟨f60, ⟨f61, f62⟩⟩⟩⟩, ⟨⟨⟨f63, f64⟩, ⟨f65, ⟨f66, f67⟩⟩⟩, ⟨⟨f68, f69⟩, ⟨f70, ⟨f71, f72⟩⟩⟩⟩⟩⟩⟩
end F78B

namespace F78L
open ugQ
private def tbl : Lean.RArray Formula := (.branch 47 (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.mulL (-2) (.var 18))))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.mulL 2 (.var 18))))) (.branch 10 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL 3 (.var 0)) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL 2 (.var 3))) (.neg (.var 6))))) (.branch 13 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-32) (.var 19))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.mulL 32 (.var 19))))) (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-32) (.var 20)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL 32 (.var 20))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 19) (.neg (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 19))) (.var 20)) (.mulL 2 (.var 21))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 13) (.mulL (-2) (.var 20))) (.mulL (-2) (.var 21))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.neg (.var 4))) (.var 6)) (.var 9)) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))) (.neg (.var 9))) (.var 10))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-2) (.var 25))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.mulL 2 (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 25))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 10)) (.mulL (-8) (.var 22))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 10))) (.mulL 8 (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 5)) (.mulL 2 (.var 10))) (.var 14)) (.mulL (-16) (.var 22)))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL 2 (.var 6))) (.mulL (-2) (.var 7))) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.mulL 2 (.var 3)) (.neg (.var 4))) (.mulL 2 (.var 6)))))) (.branch 31 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 16))))))) (.branch 33 (.leaf (.le (.num 0) (.var 17))) (.branch 34 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 17))))) (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 23))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL 2 (.var 23))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 16)))) (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 24))))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 16))) (.mulL 2 (.var 24))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 7)) (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 16)) (.mulL 2 (.var 24)))) (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 15))) (.neg (.var 16)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.mulL 2 (.var 7))) (.var 8)) (.var 9)) (.neg (.var 10))) (.neg (.var 12))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.both (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.var 7)) (.var 8)) (.var 9)) (.neg (.var 15))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 10)) (.var 12)) (.mulL (-4) (.var 16))) (.var 17))) (.both (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.var 10)) (.var 12)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15)))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.num (-32)) (.var 7)))))) (.branch 45 (.leaf (.le (.num 0) (.var 9))) (.branch 46 (.leaf (.le (.num 0) (.neg (.var 9)))) (.leaf (.le (.num 0) (.add (.neg (.var 0)) (.var 5)))))))))) (.branch 71 (.branch 59 (.branch 53 (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-1)) (.var 5))))) (.branch 49 (.leaf (.le (.num 0) (.add (.var 11) (.mulL (-2) (.var 26))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 11))) (.mulL 2 (.var 26))))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 11)) (.mulL (-8) (.var 27))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.num 7) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27))))) (.leaf (.le (.num 0) (.add (.var 27) (.mulL (-2) (.var 28)))))))) (.branch 56 (.branch 54 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 27))) (.mulL 2 (.var 28))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.var 12) (.mulL (-2) (.var 26)))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 12)))) (.both (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 12)) (.mulL (-8) (.var 29)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 5)) (.neg (.var 12))) (.mulL 8 (.var 29)))))))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27)))))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 14)) (.mulL (-16) (.var 28)))))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))))))))) (.branch 65 (.branch 62 (.branch 60 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 4)) (.neg (.var 6))) (.mulL 2 (.var 7))) (.var 8)))) (.branch 61 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL 5 (.var 0))) (.mulL 4 (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL 4 (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.var 4) (.neg (.var 7)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL 2 (.var 4))) (.neg (.var 6)))))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.var 4) (.neg (.var 7)))) (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.num (-1)) (.var 8))))))) (.branch 64 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-120) (.var 0))) (.mulL 99 (.var 1))) (.mulL 41 (.var 2))) (.mulL (-14) (.var 3))) (.mulL (-20) (.var 4))) (.mulL 18 (.var 5))) (.mulL 27 (.var 6))) (.mulL 7 (.var 7))) (.mulL (-20) (.var 8))) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-232) (.var 13))) (.mulL (-6) (.var 14))) (.neg (.var 15))) (.mulL (-80) (.var 16))) (.mulL 20 (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 25)))) (.le (.num 0) (.var 25))))))) (.branch 68 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-12)) (.var 3))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 14)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.num (-1)) (.var 0))))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num (-2)) (.neg (.var 14)))) (.le (.num 0) (.add (.num 1) (.var 14))))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 22)))) (.le (.num 0) (.var 22)))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.num (-1)) (.var 16)))))))))) (.branch 83 (.branch 77 (.branch 74 (.branch 72 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 23)))) (.le (.num 0) (.var 23)))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 24)))) (.le (.num 0) (.add (.num (-3)) (.var 24))))) (.leaf (.alt (.le (.num 0) (.add (.num (-4)) (.neg (.var 23)))) (.le (.num 0) (.add (.num 3) (.var 23))))))) (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 22)))) (.le (.num 0) (.add (.num (-5)) (.var 22))))) (.branch 76 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.num (-1)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 19)))) (.le (.num 0) (.add (.num (-2)) (.var 19)))))))) (.branch 80 (.branch 78 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.num (-1)) (.var 21))))) (.branch 79 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 22)))) (.le (.num 0) (.add (.num (-16)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 18)))) (.le (.num 0) (.add (.num (-32)) (.var 18))))))) (.branch 81 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.num (-1)) (.var 17))))) (.branch 82 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.num (-1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 16)))) (.le (.num 0) (.add (.num (-20)) (.var 16))))))))) (.branch 89 (.branch 86 (.branch 84 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 24)))) (.le (.num 0) (.add (.num (-10)) (.var 24))))) (.branch 85 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.num (-1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.add (.num (-11)) (.neg (.var 23)))) (.le (.num 0) (.add (.num 10) (.var 23))))))) (.branch 87 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 16)))) (.le (.num 0) (.add (.num (-7)) (.var 16))))) (.branch 88 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 16)))) (.le (.num 0) (.add (.num (-8)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 24)))) (.le (.num 0) (.add (.num (-4)) (.var 24)))))))) (.branch 92 (.branch 90 (.leaf (.alt (.le (.num 0) (.add (.num (-3)) (.neg (.var 15)))) (.le (.num 0) (.add (.num 2) (.var 15))))) (.branch 91 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 4)))) (.le (.num 0) (.add (.num (-23)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 18)))) (.le (.num 0) (.add (.num (-11)) (.var 18))))))) (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 22)))) (.le (.num 0) (.add (.num (-6)) (.var 22))))) (.branch 94 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 25)))) (.le (.num 0) (.add (.num (-21)) (.var 25))))))))))))
private theorem cert (c : Int.Internal.Linear.Context) (h : present c tbl) : False :=
 sumFalse c tbl (.step 40 (.step 64 (.step 65 (.sum 21 22 0x1401040207e1403a248170a10ac02048140212780f01807018036020190100c3a0051d00260741103a07821034500182f00b2d80324c00c68002) (.step 66 (.step 67 (.step 68 (.step 69 (.sum 22 23 0x24c08a0be2080407e01a1d00e056010120500424f00f0180381e60d8080320200c04982ce800a3a00260740881d01e1aa068568180a40580180a58c00802000) (.sum 16 6 0x808a0888208008381030100c)) (.sum 21 22 0x18110120860103f0a01d0210ac20050010240201083c07824032120180800b3a0051d00260741103a07821034300180f00b0100304c00ca8002)) (.step 68 (.step 69 (.sum 22 23 0x28408a17a218528820101f800876022170040481401093c03c0600e0808360200c8080301420b3a0028e800981d0220740787181a13e0601b0160e002171002) (.sum 16 6 0x808a0888208008381030100c)) (.step 69 (.sum 22 23 0x28408a0602205e88614a2080407e0021d80885c010120500424f00f0508360200c8080301420b3a0028e800981d0220740787181a13e0601b0160e002171002) (.sum 16 6 0x808a0884208008381030100c)))) (.sum 21 22 0x1810816882008400081f84f0e80785612028008120080840e03c140190a20c049059d0028e801303a0881d03c1101a15c0c0540580400cb1002))) (.step 39 (.sum 21 23 0xb0200040fc3e0740902e016168210ac360501d0270081201c0800c0380c01b0e80c8480602002ce80147400981d0440e81e1800c0780584c00ca8002) (.step 39 (.sum 21 21 0x207e1403b3ba15a7c09c02048140211400f81807018036020190100c3a0051d00260741103a078210340e016120061080205000cb8002) (.step 39 (.step 67 (.sum 21 23 0x3a2181e1000207e17c3a00e170210ac2785001024002108180701803615c190900c040059d0028e801303a0881d03c0901a1800c0780584c00ca8002) (.step 68 (.step 70 (.sum 14 9 0x208c221908021d085c21688502100832) (.sum 21 23 0x78230040fc280740842b08014004090080420601c0600d84806424030100167400a3a004c0e8220740f042068600301e016020060480207000ca8002)) (.sum 21 22 0x181100f0800103f0be1d0070b81085613c28008120010842b832120180800b3a0051d00260741103a07812034300180f00b03a0206900ca8002))) (.step 71 (.sum 21 24 0x1e0470081f8500e810856100280801203c08c080420601c0600d84806424030100167400a3a004c0e8220740f042068600301e016020060480207000ca8002) (.sum 13 4 0x847213908883c)))))) (.step 72 (.sum 15 9 0x509010e8216842b085050982120420080a) (.step 73 (.step 74 (.sum 21 24 0x8004a784248040fc0887608428b88121e108c388420601c0e00d80806404030100167400a3a004c0e8220740f104068600301e0160a4060480207000ca8002) (.step 67 (.step 75 (.sum 17 13 0x100962849021d810a2204814230210a005100260411020782034080c) (.step 61 (.sum 22 18 0x9102580287e1901e80a8760941681605609e1402a04802a1080f0380780d8050320140c0118160160302080839800832000) (.step 76 (.sum 24 20 0x880098d9809608008600f07e09687a0108780aa0740de05a0ed0500fc04803f04205a0380b403601e03201e03004401e0e9018069016197006564002) (.step 77 (.sum 18 5 0x2009a40260085a400980820) (.step 78 (.sum 24 22 0x8809c91009a01c88600507e03487a03907400605c04f05005404801504201e03804d03600a03200a03001102c48802804882200f81a04e01802b8160b30061c3802) (.step 68 (.step 79 (.sum 26 23 0x82809e348027366009a00782203e308600781f813387a041e1e036507406b41681da05007e012007e04203480e003c03200f00c01a402a6cc00a01b30220f8c0604140100fac030b9a002) (.step 80 (.step 81 (.sum 27 23 0x54c2880a8050051809c03bf10c01401f825943d026e07405fe0b413c01402a002401e0038063a06c02800c805001800a302a91000512200098122011024401e077c030077a0586ba0031d11802) (.sum 26 23 0x1cd8a203f02801e909e0a1e21803c07e030c1e80ae8780cbe1d01c505a0ed01403f004805a00e02d003601e00c8078030d9800a366002606cc0881b301e10ae0601a401603d2039590002)) (.step 81 (.step 82 (.sum 24 23 0x65b8a411b8a01f209e46009c00a08800a07e06687a01587811b87421d05a1e38501ed84804603801403201403008c02a91002891002604882204881e0f900e1c780a3de002) (.sum 23 22 0x28c5201d8a204c10c0181f82803d02687403a0b413a1402a4240298420480701200d80601900c030ae00515c009815c1102b81e0a00300a805879003228002)) (.step 83 (.sum 22 25 0x3be0a63402884f0a04302786809c0101f81387a13c1d08b05a27c141df04c28c1201803808c0d8080320200c00d02ae800a3a00260740881d01e0560588600e5da00815800) (.sum 25 23 0x7a42980411440eb08600903f00ea1e80790f00ec87402b82d03ae1401e90940fd84803e42101b00e01b006c02403201201841400a20a004c08282204140f05a40600fc02c678002))))) (.step 82 (.sum 22 23 0xd50a4480270b009a0342180307e1181e82e07418a1685a0501741201e0400480e0060320180c02402aae00a2600260620881301e040060030162a401926002) (.sum 24 21 0xa30a404808808708600c07e04787a01d87808807403a05a09d0500a9048053042018032018030ae0028ae002605702205701e0db018054016082006450002)))))))) (.step 84 (.step 75 (.sum 17 13 0x100962849021d810a2204814230210a005100260411020782034080c) (.step 61 (.sum 22 18 0x3982a2440964602180287e1901e80a8760941681605609e1402a04802a1080f0380780d8050320140c01181601603020808) (.step 77 (.sum 24 22 0x2b20a888009a6cc09628288600787e06407a04487409105a07685007e04801f84202d03805a03600f03200f03044002602202002201e06401803481601080c12e806) (.sum 24 22 0x5640a8a3009a50508600f07e0c807a08907404885a0ed0500fc04803f04205a0380b403601e03201e030d9802888002609582204401e0c801806901602100c25d006)))) (.step 75 (.sum 17 13 0x100962849021d810a2204814230210a005100260411020782034080c) (.step 61 (.sum 22 18 0x9102583208600a1f86407a02a1d82505a058158278500a81200a84203c0e01e0360140c8050300460580580c082020e6002) (.step 76 (.sum 23 20 0x880131b3025803c3f06407a0890e80be1703782d0768500fc09007e1081681c05a03601e06403c0c01100f06401806902c100030974032b2002) (.step 77 (.sum 18 5 0x2009a40260085a400980820) (.step 78 (.sum 24 22 0x8809c91009a00507e03487a03907402285c04f05005404801504201e03804d03600a03200a03001102c48802804882200f81a04e01802b81601c80c0b30061c3802) (.step 66 (.step 79 (.sum 24 23 0x15c09e23009c91009a00508400507e0b707a03907404e05c04785a04f05005404801504202303800a03200a03004602a48802804882204e0180ae01014d00c20f0061ef002) (.step 83 (.sum 21 23 0x77c2994013ca38860103f09e1d0f70b83f05a27c283be130a3090278400601c0600d80806404030e80147400981d0440e81e0700b14003834010b8002) (.step 85 (.sum 23 23 0x28c2a80303f05007a04d0e80981700e82d04e85014c09014611814c2102403809006c0300c806018570028ae004c0ae08815c0f05001805402c10e03079003228002) (.sum 22 23 0xa80aa14c278260860101f82787a09e1d03185c0bc16850050150110180380c00d8080320200c3a0028e800981d022074078278180700582980e1a801970002)))) (.step 82 (.sum 21 22 0xe81487009ce804d00c218020fc1907a0b83a01c1704b0b4270501402404c1000c07002034010190080c01c054e8028074110100607600c63002) (.sum 23 21 0x518a40481080181f82803d02687404c0b8074168274280548480530840300c806018570028ae004c0ae08815c0f05001805402c10e03079003228002))))))))))) (.step 39 (.sum 14 8 0x21d085a2158850a138848210080a) (.step 39 (.sum 21 21 0x207e1503b3da158040a34804e150211400f81807018036020190100c3a0051d00260741103a078250340e016130061080205000cb8002) (.step 39 (.step 86 (.sum 14 9 0x20ac424887421688562140844210080a) (.step 74 (.sum 21 24 0x24056400250601240207e0f03a0481704d0ac160500c0220481081807038036020190100c040059d0028e801303a0881d03c1a81a1800c0780584c00ca8002) (.step 71 (.step 81 (.step 87 (.step 88 (.sum 13 3 0x42c115884e) (.sum 13 3 0x42c115c84a)) (.step 75 (.sum 17 13 0x20ae045140258211c087604288211810850028801302088103c101a) (.sum 22 22 0xf90258bd0920121f8140781901d00a05c1501685a05017a1101b0380d80d8090320240c0300280c0098018220060786401807e0582700a0ea0219e002))) (.step 89 (.step 87 (.step 88 (.sum 13 3 0x42c115884e) (.sum 13 3 0x42c115c84a)) (.step 75 (.sum 17 12 0x459082ba012c087604288210a005100260411020782034080c) (.sum 22 22 0x9c28be40962f42480487e0501e0640740281705405a1681405e84406c0e0360360240c8090300c00a0300260060880181e1900601f8160ea0219e002))) (.step 87 (.sum 14 8 0x22ca0ae228887421688562140840) (.step 90 (.step 84 (.step 67 (.step 91 (.sum 16 8 0x90b6288608782874305628184810380c) (.sum 13 4 0x85b22d114480e)) (.sum 25 22 0x1fb1641f20ae33c054011e288ca010c01207e02803c044e1d00ae0b40eb85003e42101b00e01b006c02403201201841400a20a004c08282204140f06400600fc02c0ea008)) (.step 91 (.step 92 (.sum 16 14 0x80b850b608a8187430561036102c101a181808162810180c18083806) (.step 61 (.sum 12 3 0x8b487a856) (.sum 22 23 0x1c00b82342d8540b20101f87b87a09e1d06705a140140180380200d0080320200c03802ae800a3a00260740881d01e09e060468101da030278085c60198c002))) (.sum 13 4 0x85b22d114480e))) (.step 68 (.step 80 (.step 75 (.sum 17 13 0x20ae045040258211c087604288211a005100260411020782034080c) (.sum 22 21 0x5e8b209c28be40960121f8140781901d00a05c1501685a05006c0e0360360240c8090300c00a0300260060880181e1900601f8160ea0219e002)) (.step 75 (.step 62 (.sum 21 19 0xa82c8081440207e2803e05e168510ac280500601c0600d80806404030e80147400981d0440e81e0700b0680217000428000) (.step 62 (.sum 21 19 0x502d015164010a29e04b0021f80d0f80a0500181c0180d80206401030d80146c00981b0440d81e0200d00e0585c00403800) (.step 93 (.sum 21 19 0x1a2e8281680a8b2008514f0258010fc0a0500181c0180d80206401030d80146c00981b0440d81e0200d00e0585c00403800) (.step 92 (.sum 21 22 0x70175000b815059090288040fc3007d1803a0e2158500a00c0381c01b0100c8080602002ce80147400981d0440e81e0440d07805824010a8002) (.sum 23 22 0x1c05c0258b4015164f702580044400087e0150f802a1d8050280038380020640040c0038154500288a004c08a0881140f01201a00c01805202018c0101f000))))) (.sum 22 21 0x5e8b209c28be40960121f8140781901d00a05c1501685a05006c0e0360360240c8090300c00a0300260060880181e1900601f8160ea0219e002))) (.step 80 (.step 75 (.sum 17 13 0x20ae045040258211c087604288211a005100260411020782034080c) (.sum 22 20 0x17a2c8270a2f902581b0880121f8140781901d00a05c1501685a0500240c8090300c00a0300260060880181e1900601f8160ea0219e002)) (.step 75 (.step 62 (.sum 21 18 0x54164040a2060440081f8a00f81785a1442b0a01400806404030e80147400981d0440e81e0700b0680217000428000) (.step 62 (.sum 21 18 0x281680a8b2008514f0258061100087e0343e0281400206401030d80146c00981b0440d81e0200d00e0585c00403800) (.step 93 (.sum 21 18 0xd174140b40545900428a7812c030880043f0281400206401030d80146c00981b0440d81e0200d00e0585c00403800) (.step 66 (.step 92 (.sum 21 22 0x70175000b815059090288181100207e1803e8c01d0710ac280501001b0100c8080602002ce80147400981d0440e81e0440d07805824010a8002) (.sum 23 22 0x1c05c0258b4015164f702580044200087e0150f802a1d8050280038380020640040c0038154500288a004c08a0881140f01201a00c01805202018c0101f000)) (.sum 21 18 0x281680a8b2008514f0258061080087e050280040c802061b0028d80130360881b03c0401a01c0b01a0205c0040a000))))) (.sum 22 20 0x17a2c8270a2f902581b0880121f8140781901d00a05c1501685a0500240c8090300c00a0300260060880181e1900601f8160ea0219e002)))))))) (.step 94 (.step 91 (.sum 23 24 0x5c0179a402d82a04700207e4500e90a21581402802a0440180700600d8020191740302e00587400a0e801300e82201d03c5620691400c0c6016690020d10030b1004428006) (.sum 24 24 0x9e0bc2350b61f808e00c07e07687403e05a0f00500fc04404803809003601803206703004f02cae0028ae002605702205701e07681807b81611a80e13280a002006428802005000)) (.step 91 (.step 84 (.sum 24 23 0xca00b63980a81a408e00a07e0e007846007407585a47a8560c80500d204403c03807803601403201403091002891002604882204881e46001804601665001047c00c082008) (.step 92 (.sum 15 7 0x42f205c08a810b820d84170802) (.sum 24 24 0x5400b81a70b607e8a81f808e00c07e07b87816d87413505a0f00500fc0440480380180340180320180300a802aae0028ae002605702205701e16d8180d381006c80c1ec008522802))) (.step 68 (.step 92 (.sum 15 5 0x10bc817020d8417080a) (.step 61 (.sum 21 20 0x2a0470081f8a00f41785a1442b0a0140540880c0380c01b0100c808061d0028e801303a0881d03c0e016020050680217000428000) (.sum 24 23 0x2980b82a008e01007e11a87a09e07410f05a14005015004406003806d03602003202003005302ae80028e8002607402207401e09e01804681603300c05780834b8065e9802))) (.step 92 (.sum 15 5 0x10bc817020d8417080a) (.step 61 (.sum 21 19 0x150238181100207e2803d05e168510ac28050150220100c808061d0028e801303a0881d03c0e016020050680217000428000) (.sum 24 23 0x2980b82a008e03688801007e11a87a09e07410f05a14005015004402983802003202003005302ae80028e8002607402207401e09e01804681603300c05780834b8065e9802))))))))) (.sum 15 9 0x509210e8216842b0850409ca110420080a))))))) h (by decide +kernel)
theorem row {i b v k r e w g a z u n D d₁ d₂ χ middle:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1) (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<=i \/ 2<=a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\ (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁) (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\ 8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*D+χ+232*d₁+6*d₂+z+20*(2*r-middle) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,_⟩:=ft
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 rw [← mix]
 by_contra! bad
 have f0 : ((0:ℤ) ≤ (i)) := by clear * - ii; omega
 have f1 : ((0:ℤ) ≤ (i) + (-(b))) := by clear * - bi; omega
 have f2 : ((0:ℤ) ≤ (b)) := by clear * - bn; omega
 have f3 : ((0:ℤ) ≤ (v)) := by clear * - vn; omega
 have f4 : ((0:ℤ) ≤ (1:ℤ) + (-(i)) + (-(v))) := by clear * - iv; omega
 have f5 : ((0:ℤ) ≤ (e)) := by clear * - en; omega
 have f6 : ((0:ℤ) ≤ (1:ℤ) + (-(e))) := by clear * - eu; omega
 have f7 : ((0:ℤ) ≤ (r) + (-(e)) + (-2)*(((r-e)/2))) := by clear * - er; omega
 have f8 : ((0:ℤ) ≤ (-(r)) + (e) + (2)*(((r-e)/2))) := by clear * - er; omega
 have f9 : ((0:ℤ) ≤ (r)) := by clear * - rn; omega
 have f10 : ((0:ℤ) ≤ (i) + (k)) := by clear * - ki; omega
 have f11 : ((0:ℤ) ≤ (3)*(i) + (-(b)) + (-4)*(v) + (2)*(k) + (-(w))) := by clear * - so; omega
 have f12 : ((0:ℤ) ≤ (a)) := by clear * - an; omega
 have f13 : ((0:ℤ) ≤ (z)) := by clear * - zn; omega
 have f14 : ((0:ℤ) ≤ (g) + (-32)*((g/32))) := by clear * - gd; omega
 have f15 : ((0:ℤ) ≤ (-(g)) + (32)*((g/32))) := by clear * - gd; omega
 have f16 : ((0:ℤ) ≤ (z) + (-32)*((z/32))) := by clear * - zd; omega
 have f17 : ((0:ℤ) ≤ (-(z)) + (32)*((z/32))) := by clear * - zd; omega
 have f18 : ((0:ℤ) ≤ ((g/32)) + (-((z/32))) + (-2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f19 : ((0:ℤ) ≤ (1:ℤ) + (-((g/32))) + ((z/32)) + (2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f20 : ((0:ℤ) ≤ (d₁) + (-2)*((z/32)) + (-2)*((((g-z)/32)/2))) := by clear * - pay1 gd zd; omega
 have f21 : ((0:ℤ) ≤ (k) + (-(r)) + (w) + (z) + (-(u))) := by clear * - ord; omega
 have f22 : ((0:ℤ) ≤ (-(k)) + (r) + (-(w)) + (-(z)) + (u)) := by clear * - ord; omega
 have f23 : ((0:ℤ) ≤ (u) + (-2)*((u/2))) := by omega
 have f24 : ((0:ℤ) ≤ (1:ℤ) + (-(u)) + (2)*((u/2))) := by omega
 have f25 : ((0:ℤ) ≤ (u) + (D) + (-2)*((u/2))) := by clear * - lo; omega
 have f26 : ((0:ℤ) ≤ (e) + (u) + (-8)*(((e+u)/8))) := by clear * - tw; omega
 have f27 : ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(u)) + (8)*(((e+u)/8))) := by clear * - tw; omega
 have f28 : ((0:ℤ) ≤ (2)*(e) + (2)*(u) + (d₂) + (-16)*(((e+u)/8))) := by clear * - pay2; omega
 have f29 : (((0:ℤ) ≤ (k) + (2)*(w) + (-2)*(g) + (-(a))) ∨ ((0:ℤ) ≤ (2)*(k) + (-(r)) + (2)*(w))) := by have h_ := mid.shift; clear * - h_; omega
 have f30 : ((0:ℤ) ≤ (xx)) := by clear * - xn; omega
 have f31 : ((0:ℤ) ≤ (i) + (r) + (-2)*(xx)) := by clear * - xu; omega
 have f32 : ((0:ℤ) ≤ (y0)) := by clear * - yn; omega
 have f33 : ((0:ℤ) ≤ (1:ℤ) + (-(y0))) := by clear * - yu; omega
 have f34 : ((0:ℤ) ≤ (χ) + (-2)*((χ/2))) := by clear * - xe; omega
 have f35 : ((0:ℤ) ≤ (-(χ)) + (2)*((χ/2))) := by clear * - xe; omega
 have f36 : ((0:ℤ) ≤ (1:ℤ) + (χ) + (xx)) := by clear * - xl; omega
 have f37 : ((0:ℤ) ≤ (xx) + (-2)*((xx/2))) := by omega
 have f38 : ((0:ℤ) ≤ (1:ℤ) + (-(xx)) + (2)*((xx/2))) := by omega
 have f39 : (((0:ℤ) ≤ (-(xx))) ∨ (((0:ℤ) ≤ (-(g)) + (xx)) ∨ (((0:ℤ) ≤ (-(xx)) + (2)*((xx/2))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (-(χ)) + (-(xx)))))) := by clear * - odd xn; by_cases h1 : 0 < xx; swap; { left; omega }; by_cases h2 : xx < g; swap; { right; left; omega }; by_cases h3 : xx % 2 = 1; swap; { right; right; left; omega }; right; right; right; have := odd h1 h2 h3; omega
 have f40 : (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (2)*(g) + (a) + (z) + (-(u)) + (-(D)) + (4)*(xx) + (-(y0))) ∨ (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (g) + (a) + (z) + (-(χ)) + (4)*(xx) + (-(y0))) ∧ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0)))) := by clear * - tie; omega
 have f41 : (((0:ℤ) ≤ (r) + (e) + (w) + (-2)*(g) + (-(a)) + (-(z)) + (u) + (D) + (-4)*(xx) + (y0)) ∨ (((0:ℤ) ≤ (-(g)) + (u) + (D) + (-(χ))) ∧ ((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)))) := by clear * - tie; omega
 have f42 : (((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)) ∨ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0))) := by clear * - tie; omega
 have f43 : ((0:ℤ) ≤ (-32:ℤ) + (g)) := by clear * - ge gd; omega
 have f44 : ((0:ℤ) ≤ (z)) := by clear * - zz; omega
 have f45 : ((0:ℤ) ≤ (-(z))) := by clear * - zz; omega
 have f46 : ((0:ℤ) ≤ (-(i)) + (e)) := by have := no (by clear * - ge; omega); clear * - this; omega
 have f47 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by clear * - ve vn iv ii; omega
 have f48 : ((0:ℤ) ≤ (n) + (-2)*((n/2))) := by omega
 have f49 : ((0:ℤ) ≤ (1:ℤ) + (-(n)) + (2)*((n/2))) := by omega
 have f50 : ((0:ℤ) ≤ (e) + (n) + (-8)*(((n+e)/8))) := by omega
 have f51 : ((0:ℤ) ≤ (7:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8))) := by omega
 have f52 : ((0:ℤ) ≤ (((n+e)/8)) + (-2)*((((n+e)/8)/2))) := by omega
 have f53 : ((0:ℤ) ≤ (1:ℤ) + (-(((n+e)/8))) + (2)*((((n+e)/8)/2))) := by omega
 have f54 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (D) + (-2)*((n/2)))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (nd hu hn (by omega)).1; omega
 have f55 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ (((0:ℤ) ≤ (-(e)) + (-(D))) ∨ (((0:ℤ) ≤ (2)*(e) + (D) + (-8)*(((D+2*e)/8))) ∧ ((0:ℤ) ≤ (-2)*(e) + (-(D)) + (8)*(((D+2*e)/8)))))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; rcases (nd hu hn (by omega)).2 with h1|h2; { left; omega }; right; omega
 have f56 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).1; omega
 have f57 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (2)*(e) + (d₂) + (-16)*((((n+e)/8)/2)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).2; omega
 have f58 : ((0:ℤ) ≤ (r) + (w) + (-2)*(g) + (-(a))) := by clear * - wm; omega
 have f59 : ((0:ℤ) ≤ (-(r)) + (-(w)) + (2)*(g) + (a)) := by clear * - wm; omega
 have f60 : ((0:ℤ) ≤ (2:ℤ) + (5)*(i) + (4)*(r) + (-2)*(e) + (-5)*(w) + (4)*(g)) := by clear * - wp; omega
 have f61 : (((0:ℤ) ≤ (r) + (-(g))) ∨ ((0:ℤ) ≤ (i) + (-4)*(v) + (2)*(r) + (-(w)))) := by clear * - wv; omega
 have f62 : (((0:ℤ) ≤ (r) + (-(g))) ∨ (((0:ℤ) ≤ (-(v))) ∨ (((0:ℤ) ≤ (1:ℤ) + (-(a))) ∧ ((0:ℤ) ≤ (-1:ℤ) + (a))))) := by clear * - va vn iv ii; omega
 have f63 : ((0:ℤ) ≤ (-1:ℤ) + (-120)*(i) + (99)*(b) + (41)*(v) + (-14)*(k) + (-20)*(r) + (18)*(e) + (27)*(w) + (7)*(g) + (-20)*(a) + (-(z)) + (-2)*(D) + (-232)*(d₁) + (-6)*(d₂) + (-(χ)) + (-80)*(xx) + (20)*(y0)) := by clear * - bad; omega
 have f64 : (((0:ℤ) ≤ (-1:ℤ) + (-((u/2)))) ∨ ((0:ℤ) ≤ ((u/2)))) := by omega
 have f65 : (((0:ℤ) ≤ (11:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-12:ℤ) + (k))) := by omega
 have f66 : (((0:ℤ) ≤ (-1:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (d₂))) := by omega
 have f67 : (((0:ℤ) ≤ (-(i))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (i))) := by omega
 have f68 : (((0:ℤ) ≤ (-2:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (1:ℤ) + (d₂))) := by omega
 have f69 : (((0:ℤ) ≤ (-1:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (((e+u)/8)))) := by omega
 have f70 : (((0:ℤ) ≤ (-(xx))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (xx))) := by omega
 have f71 : (((0:ℤ) ≤ (-1:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ ((χ/2)))) := by omega
 have f72 : (((0:ℤ) ≤ (2:ℤ) + (-((xx/2)))) ∨ ((0:ℤ) ≤ (-3:ℤ) + ((xx/2)))) := by omega
 have f73 : (((0:ℤ) ≤ (-4:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ (3:ℤ) + ((χ/2)))) := by omega
 have f74 : (((0:ℤ) ≤ (4:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (-5:ℤ) + (((e+u)/8)))) := by omega
 have f75 : (((0:ℤ) ≤ (-(d₁))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (d₁))) := by omega
 have f76 : (((0:ℤ) ≤ (1:ℤ) + (-((g/32)))) ∨ ((0:ℤ) ≤ (-2:ℤ) + ((g/32)))) := by omega
 have f77 : (((0:ℤ) ≤ (-((((g-z)/32)/2)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + ((((g-z)/32)/2)))) := by omega
 have f78 : (((0:ℤ) ≤ (15:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (-16:ℤ) + (((e+u)/8)))) := by omega
 have f79 : (((0:ℤ) ≤ (31:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (-32:ℤ) + (((r-e)/2)))) := by omega
 have f80 : (((0:ℤ) ≤ (-(y0))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (y0))) := by omega
 have f81 : (((0:ℤ) ≤ (-(e))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by omega
 have f82 : (((0:ℤ) ≤ (19:ℤ) + (-(xx))) ∨ ((0:ℤ) ≤ (-20:ℤ) + (xx))) := by omega
 have f83 : (((0:ℤ) ≤ (9:ℤ) + (-((xx/2)))) ∨ ((0:ℤ) ≤ (-10:ℤ) + ((xx/2)))) := by omega
 have f84 : (((0:ℤ) ≤ (-(b))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (b))) := by omega
 have f85 : (((0:ℤ) ≤ (-11:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ (10:ℤ) + ((χ/2)))) := by omega
 have f86 : (((0:ℤ) ≤ (6:ℤ) + (-(xx))) ∨ ((0:ℤ) ≤ (-7:ℤ) + (xx))) := by omega
 have f87 : (((0:ℤ) ≤ (7:ℤ) + (-(xx))) ∨ ((0:ℤ) ≤ (-8:ℤ) + (xx))) := by omega
 have f88 : (((0:ℤ) ≤ (3:ℤ) + (-((xx/2)))) ∨ ((0:ℤ) ≤ (-4:ℤ) + ((xx/2)))) := by omega
 have f89 : (((0:ℤ) ≤ (-3:ℤ) + (-(χ))) ∨ ((0:ℤ) ≤ (2:ℤ) + (χ))) := by omega
 have f90 : (((0:ℤ) ≤ (22:ℤ) + (-(r))) ∨ ((0:ℤ) ≤ (-23:ℤ) + (r))) := by omega
 have f91 : (((0:ℤ) ≤ (10:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (-11:ℤ) + (((r-e)/2)))) := by omega
 have f92 : (((0:ℤ) ≤ (5:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (-6:ℤ) + (((e+u)/8)))) := by omega
 have f93 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (v))) := by omega
 have f94 : (((0:ℤ) ≤ (20:ℤ) + (-((u/2)))) ∨ ((0:ℤ) ≤ (-21:ℤ) + ((u/2)))) := by omega
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf z) (.leaf u))) (.branch 13 (.branch 12 (.leaf n) (.leaf D)) (.branch 14 (.leaf d₁) (.leaf d₂))))) (.branch 22 (.branch 18 (.branch 16 (.leaf χ) (.branch 17 (.leaf xx) (.leaf y0))) (.branch 20 (.branch 19 (.leaf ((r-e)/2)) (.leaf (g/32))) (.branch 21 (.leaf (z/32)) (.leaf (((g-z)/32)/2))))) (.branch 26 (.branch 24 (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))) (.branch 25 (.leaf (xx/2)) (.leaf (u/2)))) (.branch 28 (.branch 27 (.leaf (n/2)) (.leaf ((n+e)/8))) (.branch 29 (.leaf (((n+e)/8)/2)) (.leaf ((D+2*e)/8))))))) ⟨⟨⟨⟨⟨⟨f0, f1⟩, ⟨f2, ⟨f3, f4⟩⟩⟩, ⟨⟨f5, ⟨f6, f7⟩⟩, ⟨f8, ⟨f9, f10⟩⟩⟩⟩, ⟨⟨⟨f11, ⟨f12, f13⟩⟩, ⟨f14, ⟨f15, f16⟩⟩⟩, ⟨⟨f17, ⟨f18, f19⟩⟩, ⟨f20, ⟨f21, f22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f23, ⟨f24, f25⟩⟩, ⟨f26, ⟨f27, f28⟩⟩⟩, ⟨⟨f29, ⟨f30, f31⟩⟩, ⟨f32, ⟨f33, f34⟩⟩⟩⟩, ⟨⟨⟨f35, ⟨f36, f37⟩⟩, ⟨f38, ⟨f39, f40⟩⟩⟩, ⟨⟨f41, ⟨f42, f43⟩⟩, ⟨f44, ⟨f45, f46⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨f47, ⟨f48, f49⟩⟩, ⟨f50, ⟨f51, f52⟩⟩⟩, ⟨⟨f53, ⟨f54, f55⟩⟩, ⟨f56, ⟨f57, f58⟩⟩⟩⟩, ⟨⟨⟨f59, ⟨f60, f61⟩⟩, ⟨f62, ⟨f63, f64⟩⟩⟩, ⟨⟨f65, ⟨f66, f67⟩⟩, ⟨f68, ⟨f69, f70⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f71, ⟨f72, f73⟩⟩, ⟨f74, ⟨f75, f76⟩⟩⟩, ⟨⟨f77, ⟨f78, f79⟩⟩, ⟨f80, ⟨f81, f82⟩⟩⟩⟩, ⟨⟨⟨f83, ⟨f84, f85⟩⟩, ⟨f86, ⟨f87, f88⟩⟩⟩, ⟨⟨f89, ⟨f90, f91⟩⟩, ⟨f92, ⟨f93, f94⟩⟩⟩⟩⟩⟩⟩
end F78L

namespace F78T
open ugQ
private def tbl : Lean.RArray Formula := (.branch 47 (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.mulL (-2) (.var 18))))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.mulL 2 (.var 18))))) (.branch 10 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL 3 (.var 0)) (.neg (.var 1))) (.mulL (-4) (.var 2))) (.mulL 2 (.var 3))) (.neg (.var 6))))) (.branch 13 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-32) (.var 19))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.mulL 32 (.var 19))))) (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-32) (.var 20)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL 32 (.var 20))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 19) (.neg (.var 20))) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 19))) (.var 20)) (.mulL 2 (.var 21))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 13) (.mulL (-2) (.var 20))) (.mulL (-2) (.var 21))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.neg (.var 4))) (.var 6)) (.var 9)) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))) (.neg (.var 9))) (.var 10))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-2) (.var 25))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.mulL 2 (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 25))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 10)) (.mulL (-8) (.var 22))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 10))) (.mulL 8 (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 5)) (.mulL 2 (.var 10))) (.var 14)) (.mulL (-16) (.var 22)))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL 2 (.var 6))) (.mulL (-2) (.var 7))) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.mulL 2 (.var 3)) (.neg (.var 4))) (.mulL 2 (.var 6)))))) (.branch 31 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 16))))))) (.branch 33 (.leaf (.le (.num 0) (.var 17))) (.branch 34 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 17))))) (.leaf (.le (.num 0) (.add (.var 15) (.mulL (-2) (.var 23))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.neg (.var 15)) (.mulL 2 (.var 23))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.var 16)))) (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 24))))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 16))) (.mulL 2 (.var 24))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 7)) (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 16)) (.mulL 2 (.var 24)))) (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 15))) (.neg (.var 16)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.mulL 2 (.var 7))) (.var 8)) (.var 9)) (.neg (.var 10))) (.neg (.var 12))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.both (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 4)) (.neg (.var 5))) (.neg (.var 6))) (.var 7)) (.var 8)) (.var 9)) (.neg (.var 15))) (.mulL 4 (.var 16))) (.neg (.var 17)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 10)) (.var 12)) (.mulL (-4) (.var 16))) (.var 17))) (.both (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.var 10)) (.var 12)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15)))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 7) (.neg (.var 10))) (.neg (.var 12))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.neg (.var 7))) (.neg (.var 8))) (.neg (.var 9))) (.var 15)) (.mulL (-4) (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.num (-32)) (.var 7)))))) (.branch 45 (.leaf (.le (.num 0) (.var 9))) (.branch 46 (.leaf (.le (.num 0) (.neg (.var 9)))) (.leaf (.le (.num 0) (.add (.neg (.var 0)) (.var 5)))))))))) (.branch 71 (.branch 59 (.branch 53 (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-1)) (.var 5))))) (.branch 49 (.leaf (.le (.num 0) (.add (.var 11) (.mulL (-2) (.var 26))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 11))) (.mulL 2 (.var 26))))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 11)) (.mulL (-8) (.var 27))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.num 7) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27))))) (.leaf (.le (.num 0) (.add (.var 27) (.mulL (-2) (.var 28)))))))) (.branch 56 (.branch 54 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 27))) (.mulL 2 (.var 28))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.var 12) (.mulL (-2) (.var 26)))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 12)))) (.both (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 12)) (.mulL (-8) (.var 29)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 5)) (.neg (.var 12))) (.mulL 8 (.var 29)))))))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 11))) (.mulL 8 (.var 27)))))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.var 10))) (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.add (.mulL 2 (.var 5)) (.var 14)) (.mulL (-16) (.var 28)))))))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.neg (.var 4))) (.var 6)))))))) (.branch 65 (.branch 62 (.branch 60 (.leaf (.le (.num 0) (.add (.add (.neg (.var 3)) (.var 4)) (.neg (.var 6))))) (.branch 61 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.neg (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-2)) (.var 4))))))) (.branch 63 (.leaf (.le (.num 0) (.var 10))) (.branch 64 (.leaf (.le (.num 0) (.neg (.var 10)))) (.leaf (.le (.num 0) (.add (.num (-1)) (.var 11))))))) (.branch 68 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.neg (.var 8))) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))) (.mulL 2 (.var 11)))))) (.branch 67 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-120) (.var 0))) (.mulL 99 (.var 1))) (.mulL 41 (.var 2))) (.mulL (-14) (.var 3))) (.mulL (-20) (.var 4))) (.mulL 18 (.var 5))) (.mulL 27 (.var 6))) (.mulL 7 (.var 7))) (.mulL (-20) (.var 8))) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-232) (.var 13))) (.mulL (-6) (.var 14))) (.neg (.var 15))) (.mulL (-80) (.var 16))) (.mulL 20 (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num (-2)) (.neg (.var 14)))) (.le (.num 0) (.add (.num 1) (.var 14))))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 22)))) (.le (.num 0) (.var 22)))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 14)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.num (-1)) (.var 5)))))))))) (.branch 83 (.branch 77 (.branch 74 (.branch 72 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.num (-1)) (.var 0))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.neg (.var 29))) (.le (.num 0) (.add (.num (-1)) (.var 29))))) (.leaf (.alt (.le (.num 0) (.neg (.var 27))) (.le (.num 0) (.add (.num (-1)) (.var 27))))))) (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-12)) (.var 3))))) (.branch 76 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.num (-1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.num (-1)) (.var 13)))))))) (.branch 80 (.branch 78 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 29)))) (.le (.num 0) (.add (.num (-2)) (.var 29))))) (.branch 79 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.num (-1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-11)) (.var 3))))))) (.branch 81 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 18)))) (.le (.num 0) (.add (.num (-17)) (.var 18))))) (.branch 82 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.num (-1)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.neg (.var 28))) (.le (.num 0) (.add (.num (-1)) (.var 28))))))))) (.branch 89 (.branch 86 (.branch 84 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-6)) (.var 3))))) (.branch 85 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.num (-1)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 29)))) (.le (.num 0) (.add (.num (-5)) (.var 29))))))) (.branch 87 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.num (-1)) (.var 17))))) (.branch 88 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 18)))) (.le (.num 0) (.add (.num (-7)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-4)) (.var 3)))))))) (.branch 92 (.branch 90 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 23)))) (.le (.num 0) (.add (.num (-6)) (.var 23))))) (.branch 91 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 27)))) (.le (.num 0) (.add (.num (-4)) (.var 27))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 23)))) (.le (.num 0) (.add (.num (-2)) (.var 23))))))) (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 3)))) (.le (.num 0) (.add (.num (-5)) (.var 3))))) (.branch 94 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 28)))) (.le (.num 0) (.add (.num (-2)) (.var 28))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 18)))) (.le (.num 0) (.var 18)))))))))))
private theorem cert (c : Int.Internal.Linear.Context) (h : present c tbl) : False :=
 sumFalse c tbl (.step 65 (.step 41 (.step 55 (.sum 12 2 0x87e86e) (.step 55 (.sum 12 2 0x87c86e) (.step 55 (.sum 12 2 0x88086e) (.step 55 (.step 54 (.sum 12 2 0x87e86c) (.step 54 (.sum 12 2 0x87c86c) (.step 54 (.sum 12 2 0x88086c) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 12 2 0x880872) (.step 67 (.step 68 (.sum 15 4 0x811021f041b080a) (.sum 16 8 0x808808861080107e106e106c10620838)) (.sum 21 22 0x1810c02084040410c8200400ec3606e1d0360e8188240b810856010240a01093c079d0028e801303a0881d03c1081a1800c0780584c00ca8002)))))))) (.step 56 (.sum 12 2 0x87e870) (.step 56 (.sum 12 2 0x87c870) (.step 56 (.sum 12 2 0x880870) (.step 54 (.sum 12 2 0x87e86c) (.step 54 (.sum 12 2 0x87c86c) (.step 54 (.sum 12 2 0x88086c) (.step 40 (.step 69 (.step 70 (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 12 2 0x880872) (.step 67 (.step 68 (.sum 15 4 0x811021f041b080a) (.sum 16 5 0x108c80880886107e0838)) (.step 68 (.sum 15 4 0x811021f041b080a) (.sum 16 5 0x108c088a8088107e0838)))))) (.step 71 (.step 67 (.step 72 (.sum 15 6 0x2048108c110021bc4360862) (.step 73 (.sum 21 25 0x17c092ae048048238041082f88203c3e0be1c0570dc1085613c28008120010840c0380c01b0800b3a0051d00260741103a07812034300180f00b0900304c00ca8002) (.step 74 (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 15 14 0x144a308e110c220843a087210e101a882b0818202c20320031004)))) (.step 75 (.step 76 (.sum 22 25 0x1b00981482584b094160240020840822081e07c0961d80b06e0821b02086209e140020480021080c0380600d80982ce000a3800260700881c01e0840601280c3180082a000) (.sum 21 24 0x8804c0502500411c0388c010420ae208100f80487615c360ae1884f0a002048004210300e03006c1f82c600143000980c0440601e1600c0580580c00cb0002)) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 21 26 0x4c12c1208e010420be2080f0f804072020380ae1b0400d42b8620842b09e14004090008420401c0400d840059d0028e801303a0881d03c0901a1800c07805801018a8002)))))))) (.step 73 (.sum 15 4 0x812422304400870) (.step 74 (.step 77 (.sum 15 14 0x204d2894611c4230441087410de21b043110561030405a0031004) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 21 25 0x15c09a0904708e228041082f8820843e0241d85f0e42f87015c375f01a8210ac27850010240021082e059d0028e801303a0881d03c300180f00b20c0304c00ca8002))))) (.step 75 (.sum 22 24 0xe025852894110248180860102104e8820061d85706c0221905706213c140040480041084f02ce800a3a00260740881d01e0840684f81806c0580180c5c40081e000) (.sum 21 23 0x18258281280208e01c46030218041082b88201c3e0ae1b0570c40885613c28008120010842402ce80147400981d0440e81e0680d0b00602c02cb0002))))) (.step 72 (.sum 15 6 0x2048108c110021bc4360862) (.step 73 (.sum 21 25 0x17c092ae0480082105f1041087c0483b0be1c0570dc1085613c28008120010840c0380c01b05c0b3a0051d00260741103a078600301e016120060480207000ca8002) (.step 78 (.step 42 (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 21 26 0x1501389608e010420be2080f0f804072020380ae1b0400d42b8620842b09e14004090008420401c0400d840059d0028e801303a0881d03c0901a1800c0780580101826006)))) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 21 26 0x1501389608e010420be2080f0f804072020380ae1b0400d42b8620842b09e14004090008420401c0400d840059d0028e801303a0881d03c0901a1800c0780580101826006))))) (.step 79 (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 15 4 0x812421c8432080c) (.sum 15 14 0x144f109c1114220843a087210e101a882b0818202c20318047006)))) (.step 80 (.sum 21 25 0x2c0a02b04f1f0238041082b8820843e08c1d8570d82b8620442b09e14004090008420601c0600d82e059d0028e801303a0881d03c2c0180b00804a030a4010c6002) (.step 39 (.step 74 (.step 76 (.sum 24 23 0xad0a09f009801389416009000108e00288c00208402807c00687402c06e02805000204e00204800c038018036bc0028bc002605e02205e01e03801a01481605680e0b1802) (.sum 21 24 0xa04f440260031180208415c410201f0090ec2b86c15c310081704f0a002048004210300e03006c1f82c600143000980c0440601e1600c0580580c00cb0002)) (.sum 22 25 0x528941102405608e0102104f8820021d80886e13e1b04f8621401400404e010120180380c00d85002ce800a3a00260740881d01e0840684f81806c0580900c0e002171002)) (.step 39 (.sum 21 22 0x2813c020840203f0901d96d0ac0405257027008120580840c0380c01b7400a3a004c0e8220740f0520685803016016140060080201000cb0002) (.step 39 (.step 74 (.step 76 (.sum 24 24 0xab0a09d009801309415c09000108e00208c00208402d87c02b86e02785000204800084200c03801803600602aba0028ba002605d02205d01e03181a00081801481605580e0b1802) (.sum 21 24 0xa04f440260031180208415c410201f0090ec2b86c15c310081704f0a002048004210300e03006c1f82c600143000980c0440601e1600c0580580c00cb0002)) (.sum 22 25 0x528941102405608e0102104e8820841f0228760221b84e86c13a1884f050010120010420600e0300360b80b3a0028e800981d0220740784f81806c0580a00c0e002171002)) (.step 74 (.step 76 (.sum 24 24 0xab0a09d009801309415c09000108e00208c00208402d87c02b86e02785000204800084200c03801803600602aba0028ba002605d02205d01e03181a00081801481605580e0b1802) (.sum 21 24 0xa04f440260031180208415c410201f0090ec2b86c15c310081704f0a002048004210300e03006c1f82c600143000980c0440601e1600c0580580c00cb0002)) (.sum 22 25 0x528941102405608e0102104e8820841f0228760221b84e86c13a1884f050010120010420600e0300360b80b3a0028e800981d0220740784f81806c0580a00c0e002171002)))))))))))) (.step 81 (.sum 21 23 0x20288181140208417c410421f0120ec2b86c17c3100e170210ac27850010240021082e059d0028e801303a0881d03c300180f00b03a0206900ca8002) (.step 72 (.sum 15 5 0x10a2812021bc436100a) (.step 80 (.step 79 (.step 77 (.sum 23 25 0x12c0a02b213d4602680604500208419d1040421f0518378ce86c19d0c42ce170a742b0278500040900021080b8161d00283a004c03a0880740f0cf01818c02c25804057404374806) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 23 24 0xd201405702680604500208444f1040421f0ac83b2278720570dd00215813c2800204800108405c0b0e80141d002601d04403a0791400c0c6016690020e6e030b1004428006) (.sum 21 26 0x801340208417c4101e1f0180e40c0700403708e1b0c00d4238620842b09e1400409000842100167400a3a004c0e8220740f024068600301e0160c4060480207000ca8002))))) (.step 77 (.sum 15 11 0x828044f409a110421d8437886c10c4415840c1010) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 14 9 0x20a0227888221d88724158818404100c) (.sum 22 26 0xbe278cc09a010210558820161f0180720601c01986e0f61b0c006a0f61880e05613c140040480041084982ce800a3a00260740881d01e06e068568180a40584400c58c00802000)))))) (.step 71 (.step 74 (.sum 14 9 0x10a0625108e21d085c205880e8018804) (.sum 22 25 0x1c0a00a2250440900602280408412a2082107c0621d80886e12a1b04a86212c140040480141081003c0a80b3a0028e800981d0220740784f8180a40580e00e58c00802000)) (.step 73 (.sum 22 25 0x6c0a2cb02495c090030228020840be2080787c1961c02b86e0d81801205c04215827850008120008420800b1d00287400980e82203a0780901a0c00601e016098018a8002) (.step 76 (.sum 26 23 0x1db0a075c026041409001d423802408a001821007687c00041d808286e01da140006048000610a2e00288b80098117022045c0780a681a000606002a81603b603800d00c0130020227802) (.sum 22 24 0xa0283300980902280608420a2081807c01a1d08286c20a1881e85c1da140060480061085e82c9000a2400260480881201e210060560160500380f8081c6019fc002)))))))) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 24 23 0xa0840c208201407e0a00760c207204785a1008560140520ae0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.sum 21 24 0x1042040208400ec0c072060380101b0c00d4040620902e062158100a00a048100211d80f3a0051d00260741103a07811034300180f00b0e80304c00ca8002))))))))))))))) (.step 40 (.step 55 (.sum 12 2 0x87e86e) (.step 55 (.sum 12 2 0x87c86e) (.step 55 (.sum 24 23 0xa0840c208201407e0a00760c206e04785a1008560ae05209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.step 55 (.sum 23 22 0x304222a07e0a00ec8781b82702e22b8564540a48c01203c02102803e0480701200dab80145700260570440ae07818c0d0780180a402c59002829003200002) (.step 56 (.sum 12 2 0x87e870) (.step 56 (.sum 12 2 0x87c870) (.step 56 (.sum 24 23 0xa0840c208201407e0a00760c207004785a1008560ae05209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 24 23 0xa0840c208201407e0a00760c207204785a1008560ae05209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.sum 21 24 0x1042030208480ec0c072060381801a8310ac0805202028028120480848603c020157400a3a004c0e8220740f022068600301e016160060480207000ca8002))))))))))) (.step 55 (.sum 12 2 0x87e86e) (.step 55 (.sum 12 2 0x87c86e) (.step 55 (.sum 24 23 0xa0840c208201407e0a00760c206e04785a10085601405209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.step 55 (.sum 21 22 0x4108ad87e1c43b3081b8240b8ce8566302902014580090300420601c0600d831055d0028e801303a0881d03c300180f00b2100284c00ca8002) (.step 56 (.sum 12 2 0x87e870) (.step 56 (.sum 12 2 0x87c870) (.step 56 (.sum 24 23 0xa0840c208201407e0a00760c207004785a10085601405209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 24 23 0xa0840c208201407e0a00760c207204785a10085601405209a0500b804802e04203c03807803691002891002604882204881e0f001809601601a00c05a008118006348002) (.sum 21 24 0x1042030208080fc20076060390301c0c00d4188560202901014014090240424301e7400a3a004c0e8220740f032068600301e016160060480207000ca8002))))))))))))) (.step 55 (.sum 12 2 0x87e86e) (.step 55 (.sum 12 2 0x87c86e) (.step 55 (.sum 12 2 0x88086e) (.step 55 (.step 41 (.step 54 (.sum 12 2 0x87e86c) (.step 54 (.sum 12 2 0x87c86c) (.step 54 (.sum 12 2 0x88086c) (.sum 23 23 0x18210140410760800a00ec2e81b8630360c606209c0b8146158030240780423b40780900e02401b570028ae004c0ae08815c0f03181a0f003014805829003200002)))) (.sum 23 22 0x30421f887e1030ec8781b82702e22b8564540a48c01203c02102803e0480701200d818c15570028ae004c0ae08815c0f0780180a402c59002829003200002)) (.step 56 (.sum 12 2 0x87e870) (.step 56 (.sum 12 2 0x87c870) (.step 56 (.sum 12 2 0x880870) (.step 57 (.sum 12 2 0x87e872) (.step 57 (.sum 12 2 0x87c872) (.step 57 (.sum 12 2 0x880872) (.step 41 (.step 54 (.sum 12 2 0x87e86c) (.step 54 (.sum 12 2 0x87c86c) (.step 54 (.sum 12 2 0x88086c) (.step 82 (.sum 23 24 0x400148018210140410500760480e41101c00603622006a0180c4146158030240780423b40795c00a2b801302b82205703c0c60683c00c0520160e001813802050003200002) (.step 42 (.step 71 (.sum 23 24 0x2001480f02380304200a0820180fc1701d8120390140701400d40ce1580302a0120521140848a00f2b80145700260570440ae07821c0d08a0180b002c2c8030350031fa002) (.step 83 (.step 78 (.sum 23 24 0x2001487e8270df0470060840141041a01d8120390140701400d40ce1580302a0120521140848a00f006015570028ae004c0ae08815c0f03781a1140301600585900606a006) (.step 84 (.sum 15 16 0x2150a29884e087c10ac21504290846108480f04150818202c20318047006) (.step 85 (.sum 15 14 0x205528a6213821bc42e105610a4210901e082a103040594046806) (.step 86 (.sum 24 25 0xde0ac0400aa00a08401e08200c07e09407603c07203c07000806e1e006a06085600a05401605237803c91002891002604882204881e06881a0de01809001611600c06c00811200634e002) (.step 87 (.step 88 (.step 89 (.sum 15 16 0x2164a2c084e087c10ac21504290846108480f04150818202c20318047006) (.step 90 (.sum 16 11 0x80b418b0089c088208741070105c1056081610083006) (.sum 23 23 0x4802d0030420680760480e44801a80fc2b0060540240a42281091401e00c02aae00515c009815c1102b81e06f0342280602c00b00a01218c0180c80204e0031fa002))) (.sum 21 25 0x580b0200571d823804108060822003b0301c8180e06006a0b42b0081500c0a42e0425c01e0100aba0051d00260741103a078250342e01810008158030a4010c6002)) (.step 40 (.sum 24 26 0xc10ae21c0aa00c08402408205f87604807204807004386e24006a00c05401f8500d084234203c02b82cae0028ae002605702205701e06f01a0d081809981606080e12700c05b0080d500640a802) (.sum 24 26 0xc10ae21c0aa00c08402408205f87604807204807004386e24006a02b85401f8500d084234203c02b82cae0028ae002605702205701e06f01a0d081809981606080e12700c05b0080d500640a802))))))) (.sum 21 22 0x2814cc00a4010420101f8480ec0c0720442b010148040902c0425701e7400a3a004c0e8220740f0520685803016016200060080201000cb0002))) (.step 71 (.sum 23 24 0x2001480f02380304200a0820d00ec0901c80a0380a006a0670ac0181500602908a0424500780300aab80145700260570440ae0781bc0d08a0180b002c2c8030350031fa002) (.step 83 (.step 84 (.sum 23 23 0x2b02a0d20530c00a40041080c01f0060390608560b00a80101482b0230840424200780d00a8e80141d002601d04403a0781c40d08401818c02c260030b1004428006) (.step 85 (.sum 22 24 0xb002a8040a8690298c00a40082102807e0301c85806f588170b88561701480204421010a1003c0d00a9d00287400980e82203a0783881a210060c6016528032c6006) (.step 91 (.sum 21 23 0x302d840154c00a4010420801d8180e40406e0442b0201500c08c300426001e7400a3a004c0e8220740f062068600301e016260060480207000ca8002) (.step 78 (.sum 24 25 0x400aa34e09c2e208e00a08401e0820a007603c07203c07000806e1e006a06085600a05400c0520de04237803c00c02a91002891002604882204881e05c81a0de01809001611600c0a6006) (.step 92 (.step 87 (.step 88 (.step 89 (.sum 15 15 0x42c9458109c10f8215842a0846108480f04150818202c20318047006) (.step 90 (.sum 16 11 0x80b418b0089c088208741070205c10560816100c2006) (.sum 23 23 0x4802d00304200c07e0b80ec0901c89003503205c03f0ac0181500602908a0424500795c00a2b801302b82205703c10e0684500c0580160140243e0030350031fa002))) (.sum 21 25 0x580b0200571d823804108060820203f0f01d8180e40c0703003505a158040a804052170212e00f3a0051d00260741103a0782d0342e01810008158030a4010c6002)) (.sum 14 9 0x18b842b889c21d085c205880e4023006)) (.sum 21 23 0xa02e00816c200aa600520a02380410828076060390101b8010ac02044140212800f3a0051d00260741103a07821034280180700b11003034010b8002)))))) (.sum 21 22 0x2814cc00a4010420a01d8180e40205c0442b010148040902c0425701e0100aba0051d00260741103a078210342c0180b00b1080300c00cb0002)))))))) (.step 93 (.step 92 (.sum 25 24 0xb2005d08002e00041080b808200643e01fe1d00180e41700705c003508681702e90ac00405200302400a010813407801082a0e8014074009801d04400e81e01400c03180581cc0182c6006) (.step 70 (.sum 21 24 0x805d0522e06911802084034410101f8430ec0c072068381a01a80b0b81185602029018120500849a03ce80147400981d0440e81e0840d0a00602902cb1802) (.step 86 (.sum 21 24 0xb05c0a02b004108060820203f0881d8180e40c07030035042158080a4060484d01e7400a3a004c0e8220740f0420685003014016180060100200400cb2002) (.step 71 (.step 83 (.sum 17 12 0x805d06298411c108c0441021d020e0806a082b02058400c0804) (.step 75 (.step 85 (.sum 23 25 0x4d00aa02c14c0082580204710408c0041080182084f03f0220760180e40301c04d03786006a1550ac278148500240280423a00507400980741100e81e0210340a00600a00b0b2002) (.sum 21 25 0x300aa0b0530082580811c02084030410081f0440ec0c072060380181b8c00d40a856010298a010940079d0028e801303a0881d03c1081a1400c05005878018b2002)) (.sum 23 24 0x580174148258270470060840501040301f82803b0240720a00e0a001a82ec2b00c0520240901e0108e701e570028ae004c0ae08815c0f03181a0f003014805832006200002))) (.step 85 (.sum 23 25 0x160b89a01544082300104200608213c0fc0881d80603900c0701340de1801a80102e0aa85613c0a4280120140211d00283a004c03a0880740f01081a050030050058010040b2002) (.sum 21 25 0x160b8180550082100c1040207c1103b0301c8180e00606e3003502a158040a6280425001e7400a3a004c0e8220740f04206850030140161e0060100200400cb2002)))))) (.step 85 (.step 70 (.sum 23 22 0x12005d0ec08c00c1080181f00903c0500760480e40e017006c2b0060530f00847800f2b80145700260570440ae07818c0d0780180a402c05804829003200002) (.sum 24 23 0x2400bafb00aa2ea08c0060841da07e0280780500760240721f606f04e05c2038561da0521e004807804257002857002602b82202b81e03181a078018052016052006200002)) (.step 71 (.step 76 (.sum 22 23 0xc00ba0c02a83009804e238020840081f0218760301c80606e00814c280422800f200028800098100220400781201a0a00601481605205006812120030b1802) (.sum 20 21 0x100bae80980d08e01084028820107c030780e87606072050702806a01053140425003c0101a140180c816038141900c0900656802)) (.step 86 (.sum 23 23 0x9002e83c05606c0aa00c1080061f02803b02407201b0dc09817000c298048483b70795c00a2b801302b82205703c0c60683c00c0520160500243d403029003200002) (.step 94 (.sum 13 4 0x85e204902080c) (.step 76 (.sum 21 24 0xa05e2402e8481542409800c420061f0280ec090720243700614c3c0847803cc0014600098180440c01e06c0d0780602902c0a00e160060260203c00c80002) (.sum 22 22 0x642f0300baae02600308401e2080307e0ac1d81207203c1c07806a018148090480f0108e703c00c0a83c0180a40580c80e0fa0301a80810e01900002))))))))))))))))))) h (by decide +kernel)
theorem row {i b v k r e w g a z u n D d₁ d₂ χ middle:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1) (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<=i \/ 2<=a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\ (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁) (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\ 8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv0:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*D+χ+232*d₁+6*d₂+z+20*(2*r-middle) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,_⟩:=ft
 norm_num at ord gd zd
 obtain ⟨xx,y0,mix,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 rw [← mix]
 by_contra! bad
 have f0 : ((0:ℤ) ≤ (i)) := by clear * - ii; omega
 have f1 : ((0:ℤ) ≤ (i) + (-(b))) := by clear * - bi; omega
 have f2 : ((0:ℤ) ≤ (b)) := by clear * - bn; omega
 have f3 : ((0:ℤ) ≤ (v)) := by clear * - vn; omega
 have f4 : ((0:ℤ) ≤ (1:ℤ) + (-(i)) + (-(v))) := by clear * - iv; omega
 have f5 : ((0:ℤ) ≤ (e)) := by clear * - en; omega
 have f6 : ((0:ℤ) ≤ (1:ℤ) + (-(e))) := by clear * - eu; omega
 have f7 : ((0:ℤ) ≤ (r) + (-(e)) + (-2)*(((r-e)/2))) := by clear * - er; omega
 have f8 : ((0:ℤ) ≤ (-(r)) + (e) + (2)*(((r-e)/2))) := by clear * - er; omega
 have f9 : ((0:ℤ) ≤ (r)) := by clear * - rn; omega
 have f10 : ((0:ℤ) ≤ (i) + (k)) := by clear * - ki; omega
 have f11 : ((0:ℤ) ≤ (3)*(i) + (-(b)) + (-4)*(v) + (2)*(k) + (-(w))) := by clear * - so; omega
 have f12 : ((0:ℤ) ≤ (a)) := by clear * - an; omega
 have f13 : ((0:ℤ) ≤ (z)) := by clear * - zn; omega
 have f14 : ((0:ℤ) ≤ (g) + (-32)*((g/32))) := by clear * - gd; omega
 have f15 : ((0:ℤ) ≤ (-(g)) + (32)*((g/32))) := by clear * - gd; omega
 have f16 : ((0:ℤ) ≤ (z) + (-32)*((z/32))) := by clear * - zd; omega
 have f17 : ((0:ℤ) ≤ (-(z)) + (32)*((z/32))) := by clear * - zd; omega
 have f18 : ((0:ℤ) ≤ ((g/32)) + (-((z/32))) + (-2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f19 : ((0:ℤ) ≤ (1:ℤ) + (-((g/32))) + ((z/32)) + (2)*((((g-z)/32)/2))) := by clear * - gd zd; omega
 have f20 : ((0:ℤ) ≤ (d₁) + (-2)*((z/32)) + (-2)*((((g-z)/32)/2))) := by clear * - pay1 gd zd; omega
 have f21 : ((0:ℤ) ≤ (k) + (-(r)) + (w) + (z) + (-(u))) := by clear * - ord; omega
 have f22 : ((0:ℤ) ≤ (-(k)) + (r) + (-(w)) + (-(z)) + (u)) := by clear * - ord; omega
 have f23 : ((0:ℤ) ≤ (u) + (-2)*((u/2))) := by omega
 have f24 : ((0:ℤ) ≤ (1:ℤ) + (-(u)) + (2)*((u/2))) := by omega
 have f25 : ((0:ℤ) ≤ (u) + (D) + (-2)*((u/2))) := by clear * - lo; omega
 have f26 : ((0:ℤ) ≤ (e) + (u) + (-8)*(((e+u)/8))) := by clear * - tw; omega
 have f27 : ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(u)) + (8)*(((e+u)/8))) := by clear * - tw; omega
 have f28 : ((0:ℤ) ≤ (2)*(e) + (2)*(u) + (d₂) + (-16)*(((e+u)/8))) := by clear * - pay2; omega
 have f29 : (((0:ℤ) ≤ (k) + (2)*(w) + (-2)*(g) + (-(a))) ∨ ((0:ℤ) ≤ (2)*(k) + (-(r)) + (2)*(w))) := by have h_ := mid.shift; clear * - h_; omega
 have f30 : ((0:ℤ) ≤ (xx)) := by clear * - xn; omega
 have f31 : ((0:ℤ) ≤ (i) + (r) + (-2)*(xx)) := by clear * - xu; omega
 have f32 : ((0:ℤ) ≤ (y0)) := by clear * - yn; omega
 have f33 : ((0:ℤ) ≤ (1:ℤ) + (-(y0))) := by clear * - yu; omega
 have f34 : ((0:ℤ) ≤ (χ) + (-2)*((χ/2))) := by clear * - xe; omega
 have f35 : ((0:ℤ) ≤ (-(χ)) + (2)*((χ/2))) := by clear * - xe; omega
 have f36 : ((0:ℤ) ≤ (1:ℤ) + (χ) + (xx)) := by clear * - xl; omega
 have f37 : ((0:ℤ) ≤ (xx) + (-2)*((xx/2))) := by omega
 have f38 : ((0:ℤ) ≤ (1:ℤ) + (-(xx)) + (2)*((xx/2))) := by omega
 have f39 : (((0:ℤ) ≤ (-(xx))) ∨ (((0:ℤ) ≤ (-(g)) + (xx)) ∨ (((0:ℤ) ≤ (-(xx)) + (2)*((xx/2))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (-(χ)) + (-(xx)))))) := by clear * - odd xn; by_cases h1 : 0 < xx; swap; { left; omega }; by_cases h2 : xx < g; swap; { right; left; omega }; by_cases h3 : xx % 2 = 1; swap; { right; right; left; omega }; right; right; right; have := odd h1 h2 h3; omega
 have f40 : (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (2)*(g) + (a) + (z) + (-(u)) + (-(D)) + (4)*(xx) + (-(y0))) ∨ (((0:ℤ) ≤ (-(r)) + (-(e)) + (-(w)) + (g) + (a) + (z) + (-(χ)) + (4)*(xx) + (-(y0))) ∧ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0)))) := by clear * - tie; omega
 have f41 : (((0:ℤ) ≤ (r) + (e) + (w) + (-2)*(g) + (-(a)) + (-(z)) + (u) + (D) + (-4)*(xx) + (y0)) ∨ (((0:ℤ) ≤ (-(g)) + (u) + (D) + (-(χ))) ∧ ((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)))) := by clear * - tie; omega
 have f42 : (((0:ℤ) ≤ (g) + (-(u)) + (-(D)) + (χ)) ∨ ((0:ℤ) ≤ (r) + (e) + (w) + (-(g)) + (-(a)) + (-(z)) + (χ) + (-4)*(xx) + (y0))) := by clear * - tie; omega
 have f43 : ((0:ℤ) ≤ (-32:ℤ) + (g)) := by clear * - ge gd; omega
 have f44 : ((0:ℤ) ≤ (z)) := by clear * - zz; omega
 have f45 : ((0:ℤ) ≤ (-(z))) := by clear * - zz; omega
 have f46 : ((0:ℤ) ≤ (-(i)) + (e)) := by have := no (by clear * - ge; omega); clear * - this; omega
 have f47 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by clear * - ve vn iv ii; omega
 have f48 : ((0:ℤ) ≤ (n) + (-2)*((n/2))) := by omega
 have f49 : ((0:ℤ) ≤ (1:ℤ) + (-(n)) + (2)*((n/2))) := by omega
 have f50 : ((0:ℤ) ≤ (e) + (n) + (-8)*(((n+e)/8))) := by omega
 have f51 : ((0:ℤ) ≤ (7:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8))) := by omega
 have f52 : ((0:ℤ) ≤ (((n+e)/8)) + (-2)*((((n+e)/8)/2))) := by omega
 have f53 : ((0:ℤ) ≤ (1:ℤ) + (-(((n+e)/8))) + (2)*((((n+e)/8)/2))) := by omega
 have f54 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (D) + (-2)*((n/2)))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (nd hu hn (by omega)).1; omega
 have f55 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ (((0:ℤ) ≤ (-(e)) + (-(D))) ∨ (((0:ℤ) ≤ (2)*(e) + (D) + (-8)*(((D+2*e)/8))) ∧ ((0:ℤ) ≤ (-2)*(e) + (-(D)) + (8)*(((D+2*e)/8)))))))) := by clear * - nd ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; rcases (nd hu hn (by omega)).2 with h1|h2; { left; omega }; right; omega
 have f56 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (1:ℤ) + (-(e)) + (-(n)) + (8)*(((n+e)/8)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).1; omega
 have f57 : (((0:ℤ) ≤ (-1:ℤ) + (u)) ∨ (((0:ℤ) ≤ (-1:ℤ) + (-(u))) ∨ (((0:ℤ) ≤ (-(n))) ∨ ((0:ℤ) ≤ (2)*(e) + (d₂) + (-16)*((((n+e)/8)/2)))))) := by clear * - near ge; by_cases hu : u = 0; swap; { by_cases hp : 0 < u; { left; omega }; right; left; omega }; by_cases hn : 0 < n; swap; { right; right; left; omega }; right; right; right; have := (near hu hn (by omega)).2; omega
 have f58 : ((0:ℤ) ≤ (k) + (-(r)) + (w)) := by clear * - kn; omega
 have f59 : ((0:ℤ) ≤ (-(k)) + (r) + (-(w))) := by clear * - kn; omega
 have f60 : ((0:ℤ) ≤ (i) + (r) + (-(g)) + (D)) := by clear * - lg; omega
 have f61 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-2:ℤ) + (r))) := by clear * - vr vn iv ii; omega
 have f62 : ((0:ℤ) ≤ (u)) := by clear * - un; omega
 have f63 : ((0:ℤ) ≤ (-(u))) := by clear * - un; omega
 have f64 : ((0:ℤ) ≤ (-1:ℤ) + (n)) := by clear * - np; omega
 have f65 : (((0:ℤ) ≤ (r) + (w) + (-2)*(g) + (-(a)) + (n)) ∨ ((0:ℤ) ≤ (i) + (r) + (-2)*(g) + (2)*(n))) := by clear * - nv0; omega
 have f66 : ((0:ℤ) ≤ (-1:ℤ) + (-120)*(i) + (99)*(b) + (41)*(v) + (-14)*(k) + (-20)*(r) + (18)*(e) + (27)*(w) + (7)*(g) + (-20)*(a) + (-(z)) + (-2)*(D) + (-232)*(d₁) + (-6)*(d₂) + (-(χ)) + (-80)*(xx) + (20)*(y0)) := by clear * - bad; omega
 have f67 : (((0:ℤ) ≤ (-2:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (1:ℤ) + (d₂))) := by omega
 have f68 : (((0:ℤ) ≤ (-1:ℤ) + (-(((e+u)/8)))) ∨ ((0:ℤ) ≤ (((e+u)/8)))) := by omega
 have f69 : (((0:ℤ) ≤ (-1:ℤ) + (-(d₂))) ∨ ((0:ℤ) ≤ (d₂))) := by omega
 have f70 : (((0:ℤ) ≤ (-(e))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (e))) := by omega
 have f71 : (((0:ℤ) ≤ (-(i))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (i))) := by omega
 have f72 : (((0:ℤ) ≤ (-(((D+2*e)/8)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (((D+2*e)/8)))) := by omega
 have f73 : (((0:ℤ) ≤ (-(((n+e)/8)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (((n+e)/8)))) := by omega
 have f74 : (((0:ℤ) ≤ (11:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-12:ℤ) + (k))) := by omega
 have f75 : (((0:ℤ) ≤ (-(v))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (v))) := by omega
 have f76 : (((0:ℤ) ≤ (-(d₁))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (d₁))) := by omega
 have f77 : (((0:ℤ) ≤ (1:ℤ) + (-(((D+2*e)/8)))) ∨ ((0:ℤ) ≤ (-2:ℤ) + (((D+2*e)/8)))) := by omega
 have f78 : (((0:ℤ) ≤ (-(b))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (b))) := by omega
 have f79 : (((0:ℤ) ≤ (10:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-11:ℤ) + (k))) := by omega
 have f80 : (((0:ℤ) ≤ (16:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (-17:ℤ) + (((r-e)/2)))) := by omega
 have f81 : (((0:ℤ) ≤ (-((n/2)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + ((n/2)))) := by omega
 have f82 : (((0:ℤ) ≤ (-((((n+e)/8)/2)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + ((((n+e)/8)/2)))) := by omega
 have f83 : (((0:ℤ) ≤ (5:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-6:ℤ) + (k))) := by omega
 have f84 : (((0:ℤ) ≤ (-((χ/2)))) ∨ ((0:ℤ) ≤ (-1:ℤ) + ((χ/2)))) := by omega
 have f85 : (((0:ℤ) ≤ (4:ℤ) + (-(((D+2*e)/8)))) ∨ ((0:ℤ) ≤ (-5:ℤ) + (((D+2*e)/8)))) := by omega
 have f86 : (((0:ℤ) ≤ (-(y0))) ∨ ((0:ℤ) ≤ (-1:ℤ) + (y0))) := by omega
 have f87 : (((0:ℤ) ≤ (6:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (-7:ℤ) + (((r-e)/2)))) := by omega
 have f88 : (((0:ℤ) ≤ (3:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-4:ℤ) + (k))) := by omega
 have f89 : (((0:ℤ) ≤ (5:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ (-6:ℤ) + ((χ/2)))) := by omega
 have f90 : (((0:ℤ) ≤ (3:ℤ) + (-(((n+e)/8)))) ∨ ((0:ℤ) ≤ (-4:ℤ) + (((n+e)/8)))) := by omega
 have f91 : (((0:ℤ) ≤ (1:ℤ) + (-((χ/2)))) ∨ ((0:ℤ) ≤ (-2:ℤ) + ((χ/2)))) := by omega
 have f92 : (((0:ℤ) ≤ (4:ℤ) + (-(k))) ∨ ((0:ℤ) ≤ (-5:ℤ) + (k))) := by omega
 have f93 : (((0:ℤ) ≤ (1:ℤ) + (-((((n+e)/8)/2)))) ∨ ((0:ℤ) ≤ (-2:ℤ) + ((((n+e)/8)/2)))) := by omega
 have f94 : (((0:ℤ) ≤ (-1:ℤ) + (-(((r-e)/2)))) ∨ ((0:ℤ) ≤ (((r-e)/2)))) := by omega
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf z) (.leaf u))) (.branch 13 (.branch 12 (.leaf n) (.leaf D)) (.branch 14 (.leaf d₁) (.leaf d₂))))) (.branch 22 (.branch 18 (.branch 16 (.leaf χ) (.branch 17 (.leaf xx) (.leaf y0))) (.branch 20 (.branch 19 (.leaf ((r-e)/2)) (.leaf (g/32))) (.branch 21 (.leaf (z/32)) (.leaf (((g-z)/32)/2))))) (.branch 26 (.branch 24 (.branch 23 (.leaf ((e+u)/8)) (.leaf (χ/2))) (.branch 25 (.leaf (xx/2)) (.leaf (u/2)))) (.branch 28 (.branch 27 (.leaf (n/2)) (.leaf ((n+e)/8))) (.branch 29 (.leaf (((n+e)/8)/2)) (.leaf ((D+2*e)/8))))))) ⟨⟨⟨⟨⟨⟨f0, f1⟩, ⟨f2, ⟨f3, f4⟩⟩⟩, ⟨⟨f5, ⟨f6, f7⟩⟩, ⟨f8, ⟨f9, f10⟩⟩⟩⟩, ⟨⟨⟨f11, ⟨f12, f13⟩⟩, ⟨f14, ⟨f15, f16⟩⟩⟩, ⟨⟨f17, ⟨f18, f19⟩⟩, ⟨f20, ⟨f21, f22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f23, ⟨f24, f25⟩⟩, ⟨f26, ⟨f27, f28⟩⟩⟩, ⟨⟨f29, ⟨f30, f31⟩⟩, ⟨f32, ⟨f33, f34⟩⟩⟩⟩, ⟨⟨⟨f35, ⟨f36, f37⟩⟩, ⟨f38, ⟨f39, f40⟩⟩⟩, ⟨⟨f41, ⟨f42, f43⟩⟩, ⟨f44, ⟨f45, f46⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨f47, ⟨f48, f49⟩⟩, ⟨f50, ⟨f51, f52⟩⟩⟩, ⟨⟨f53, ⟨f54, f55⟩⟩, ⟨f56, ⟨f57, f58⟩⟩⟩⟩, ⟨⟨⟨f59, ⟨f60, f61⟩⟩, ⟨f62, ⟨f63, f64⟩⟩⟩, ⟨⟨f65, ⟨f66, f67⟩⟩, ⟨f68, ⟨f69, f70⟩⟩⟩⟩⟩, ⟨⟨⟨⟨f71, ⟨f72, f73⟩⟩, ⟨f74, ⟨f75, f76⟩⟩⟩, ⟨⟨f77, ⟨f78, f79⟩⟩, ⟨f80, ⟨f81, f82⟩⟩⟩⟩, ⟨⟨⟨f83, ⟨f84, f85⟩⟩, ⟨f86, ⟨f87, f88⟩⟩⟩, ⟨⟨f89, ⟨f90, f91⟩⟩, ⟨f92, ⟨f93, f94⟩⟩⟩⟩⟩⟩⟩
end F78T

theorem flatMid78 {i b v k r e w g a z u n D d₁ d₂ χ middle:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1) (nd:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<=i \/ 2<=a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\ (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁) (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\ 8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush75 i r e w g a z u D χ middle) :
 0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*D+χ+232*d₁+6*d₂+z+20*(2*r-middle) := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 . exact F78A.row ft tw nd no pol src mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 . by_cases away:2*g<=r+i \/ a+2*g<=w+r
   . by_cases wi:w<=r+i
     . exact F78B.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
       have ml:=mid.large; have en:=ft.st.en; clear * - ml gr wi ge en; omega
     exact F78L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact F78T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve (by clear * - un ord zz; omega) (by clear * - gr ii lo np; omega) (by clear * - ge gr; omega) un np nv
 . exact F78T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve kn lg vr un np nv0
 . exact F78L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)

end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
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
open scoped Matrix
set_option maxRecDepth 7500
private theorem uATW {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem uDbW {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
    (ft:Frame j l i b v k r e w g a z u n d)
    (src:g=0 -> (i=1 \/ v=1) -> e=0) :
    g=0 -> e=1 -> i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega
set_option maxHeartbeats 8200000 in
theorem uCEP (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
  (h3:Z5.Hard72 (ext (A.terminalY B)) f)
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:rationalDerivative (uuL A B)≠0)
  : uAQq (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree /\ uAYo (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,sites⟩:=uAvA data input J e Jn en gPow dPow df₂ f df hf h3
 obtain ⟨δ₁,δ₂,de1,de2,sites75⟩:=uAvA75 data input J e Jn en gPow dPow df₂ f df hf h3
 let χ:=rationalDerivative (uuL A B)
 let den:=ext (planeMap B.den)
 let g₀:=ext (planeMap (A.secondG B))
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S₀:=S ∪ terminalSupport δ ∪ terminalSupport χ ∪ terminalSupport den ∪
   terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap pole)) ∪ terminalSupport δ₁ ∪ terminalSupport δ₂ ∪ terminalSupport middle ∪ terminalSupport nd
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have fee:((∑ x∈S₀,ord x middle:ℤ)-(∑ x∈S₀,ord x nd:ℤ):ℤ)=(D.gj 1).natDegree-(2097152:ℤ):=by
   have nddeg:=ucP.udu
   have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
   unfold middle nd
   rw[uATW input.bn S₀ (by dsimp only[S₀,middle];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),
     uATW nn S₀ (by dsimp only[S₀,nd];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),nddeg]
   rfl
 have feeq:(((∑ x∈S₀,ord x middle:ℤ)-(∑ x∈S₀,ord x nd:ℤ):ℤ):ℚ)=terminalCoordinates A B r 9:=by rw[fee];rfl
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=uATW tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=uATW cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=uATW pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hc:terminalSupport y₀⊆S₀:=by
   apply Finset.Subset.trans _ le
   apply Finset.Subset.trans _ Finset.subset_union_left
   intro x hx
   dsimp only[basicSites]
   dsimp only[y₀] at hx
   simp[hx]
 have zsum:=uATW B.den_ne S₀ (by dsimp only[S₀,den];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have rr:(((∑ x∈S₀,ord x den):ℤ):ℚ)=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
   unfold den
   rw[zsum]
   push_cast
   exact uqq
 have hi:((∑x∈S₀,ord x δ:ℤ):ℚ)<=2229*(8+yDegree (terminalCoordinates A B r)/128+
     (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/32):=by
   have cl:terminalSupport δ⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hi1:((∑x∈S₀,ord x δ₁:ℤ):ℚ)<=(8+yDegree (terminalCoordinates A B r)/128+
     (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/32):=by
   have cl:terminalSupport δ₁⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ₁ S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de1
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hi2:(∑x∈S₀,ord x δ₂:ℤ)<=0:=by
   rw[ucW δ₂ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   exact de2
 have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)<=terminalCoordinates A B r 16-
    (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
   rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   have bound:=ujh _ bc
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
    (utx data input.bn input.qn input.q2 input.width).2.2.2.2
   rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
   conv_rhs at bound =>
    rw[uuL,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
   have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
   have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
   push_cast at d₁ d₂
   change (spatialDegree (rationalDerivative (uuL A B)):ℚ)<= (A.layer.den.natDegree:ℤ)-
    ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
   push_cast
   linarith only[d₁,d₂]
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    1676*ord x (ext (planeMap cut))+985*ord x (ext (planeMap pole))-24*ord x (ext (planeMap root))<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*d+264*ord x χ+ord x δ /\
    0<=201*k+86*r-85*e-68*w-101*g+d+389*i-13*b-573*v+78*ord x χ+ord x δ+88*upo A B x /\
    0<=341*k+661*r-520*e-325*w-241*g+141*d+948*i-1211*v+141*ord x χ+ord x δ-129*ord x den /\
    0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*ord x χ+174*ord x δ₁+19*upo A B x-12*ord x den+27*ord x δ₂ /\
    0<=19*k+37*r-26*e-17*w-15*g+58*i+1*b-84*v+11*d+11*ord x χ+126*ord x δ₁+4*ord x δ₂-10*ord x den /\
    0<=318*k+150*r-31*e-64*w-217*g+601*i-172*b-900*v+118*d+32*ord x χ+65*ord x δ₁+100*ord x δ₂-2*upo A B x+19*ord x den /\
    0<=14*k+20*r-18*e-27*w-7*g+120*i-99*b-41*v+2*d+ord x χ+232*ord x δ₁+6*ord x δ₂+ord x den+20*(2*r-(ord x middle-ord x nd)) /\
    0<=7*k+14*r-7*e-16*w-6*g+32*i+22*b-32*v+7*d+5*(ord x χ)+196*(ord x δ₁)+13*(ord x den)+6*(ord x (ext (planeMap cut)))-4*(ord x (ext (planeMap pole)))-10*(ord x (ext (planeMap root)))+13*(2*r-(ord x middle-ord x nd)):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(uAXn data input x (hw x)).node
   have mid:=uqy data input x ft
   rw[ai,av] at ft mid
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero -> uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0<=ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have st:=sites x
   have parts:=uAu9 data x J e gPow dPow df hf pr dlog
   have chi0: (data.pointNumbers x m).crossPolynomial=0 -> 0<=ord x χ:=by
    intro z
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have o:0<=ord x (uuL A B):=by
      rw[uuL,map_div₀,ord_div x (extend_ne nd) (extend_ne nc)]
      change _<=_-(data.pointNumbers x m).crossPolynomial
      rw[z,sub_zero,ucj];positivity
    have h:=ugV x (Z5.nz bc) bc
    unfold χ
    clear * - h o
    omega
   have pm:=moved data x m kind site pr
   have eq:=parts.2 bc
   have strong:=uAk2 data x df hf pr
   have cost:=uCEQ (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1
     st.2.1 node mid strong st.2.2.1 st.2.2.2 eq chi0
   have src:=uDbW (hp x) (u26 data input x)
   rw [ai,av] at src
   have mb:=pr.middle_lower
   have an:0<=(data.pointNumbers x m).leading:=ft.an
   have stg:=strong 0 (by clear * - an;omega) (by clear * - mb;omega)
   simp only [mul_zero,add_zero] at stg
   have extra:=uCD4 (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg st.2.2.1 st.2.2.2 eq
   have extra75:=uCD4_75 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq
   have fr176:=flatRow9x176 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq
   have fr341:=flatRow9x341 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq
   have eq75:=(uAu9_75 data x J e gPow dPow df hf pr dlog).2 bc
   have fm78:=flatMid78 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg
     (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq75
   have co75:=uCEQ75 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1 st.2.1 node (uAkI pr) src mid strong
     (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq75 chi0 ft.lo
   refine ⟨cost,?_⟩
   unfold upo
   rw [ai,av]
   refine ⟨extra.1,extra.2,extra75,fr176,fr341,?_ ,?_⟩
   . simpa only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY, den, middle, nd, sub_eq_add_neg, neg_mul] using fm78
   . simpa only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY, den, middle, nd, sub_eq_add_neg, neg_mul] using co75
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).1)
 have pa:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.1)
 have pb:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.1)
 have pc:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.1)
 have pf176:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.2.1)
 have pf341:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.2.2.1)
 have pfMid78:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.2.2.2.1)
 have pd:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.2.2.2.2)
 have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₀:=by
   intro x hx
   apply le
   simp only [S,basicSites,Finset.mem_union,hx,true_or]
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at pay pa pb pc pf176 pf341 pfMid78 pd
 rw[uACI A B S₀ sg] at pa pc pf341
 exact ⟨uCEA ac dn pay hi hχ pd hi1 hi2 rr feeq,uCD3 ac dn pa pb pc pf176 pf341 pfMid78 hi1 hi2 hi hχ rfl rr feeq⟩
end ProximityPrize.SubmissionBinaryLower.T60
