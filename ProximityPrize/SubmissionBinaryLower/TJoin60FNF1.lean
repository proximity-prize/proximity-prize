import ProximityPrize.SubmissionBinaryLower.TJoin60Core
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000
variable {i b v k r e w g a z u n D M cr mark pure out fer sy ch:ℤ}
open Int.Internal.Linear.Expr renaming var-> qV
open Int.Internal.Linear.Expr renaming mulL-> qM
open Int.Internal.Linear.Expr renaming add-> qA
open Int.Internal.Linear.Expr renaming num-> qN
open ugQ.Formula renaming le-> qL
open ugQ.Formula renaming alt-> qD
open ugQ.Formula renaming both-> qB
open ugQ.Proof renaming step-> qS
open ugQ.Proof renaming sum-> qT
open Lean.RArray renaming branch-> qR
open Lean.RArray renaming leaf-> qF
theorem jyY
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (puren:0<=pure)
 (outn:0<=out)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (pu1:i=0->v=0->k=7->r=7->e=1->w=12->g=8->a=3->1<=pure)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (sy1:fer<r->0<g->e=1->r<2*g+i-1->sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch):
 0<=(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*D)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:(-1)*r<=0:=wxQ rn
  have f10L:(-1)*i+(-1)*k<=0:=zyS ki
  have f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f12L:(-1)*a<=0:=wlr an
  have f14L:(8)*dq1+(-1)*z<=0:=by clear*-zd;omega
  have f15L:(-8)*dq1+z<=0:=by clear*-zd;omega
  have f16L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f18L:(-1)+(-1)*D<=0:=wpp lo
  have f19L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f20L:(2)*dq2+(-1)*u<=0:=by clear*-;omega
  have f21L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f23L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f26L:(-15)+(-16)*dq5+g<=0:=by clear*-;omega
  have f27L:(-1)*g<=0:=zxs g0
  have f28L:g<=0:=zvL g0
  have f29L:(-1)*i+(-1)*r+w<=0:=zvX wi
  have f33L:(-1)*cr<=0:=wlx crn
  have f34L:(-1)*mark<=0:=wlE markn
  have f35L:(-1)*pure<=0:=wls puren
  have f39L:(2)*dq7+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f40L:(-2)*dq7+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f52L:(1)+dq0<=0\/(-1)*dq0<=0:=by clear*-;omega
  have f54L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f57L:(1)+dq5<=0\/(-1)*dq5<=0:=by clear*-;omega
  have f72L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f73L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f77L:k<=0\/(1)+(-1)*k<=0:=by clear*-;omega
  have f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0:=by clear*-;omega
  have f86L:dq0<=0\/(1)+(-1)*dq0<=0:=by clear*-;omega
  have f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0:=by clear*-;omega
  have badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-29)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0:=by
   clear*-bad g0
   omega -splitDisjunctions
  have bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0:=by
   clear*-ii bi bn vn iv
   omega
  have rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0:=by
   clear*-vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq7HiL:(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  exact @qMi i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f20L f21L f23L f26L f27L f28L f29L f33L f34L f35L f39L f40L f52L f54L f57L f72L f73L f77L f84L f86L f92L badL bBitsL rBitsL dq2RemL dq7HiL dq7RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have enon:0<=e:=en
  have f23:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)+e<=0:=wnu eu
  have f6L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f7L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f9L:(-1)*a<=0:=wlr an
  have f10L:(-1)*z<=0:=wpn zn
  have f11L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f12L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f14L:(-1)+(-1)*D<=0:=wpp lo
  have f15L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f16L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f17L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f18L:(4)*dq4+(-1)*u<=0:=by clear*-;omega
  have f19L:(-3)+(-4)*dq4+u<=0:=by clear*-;omega
  have f20L:(-1)+dq1+(-2)*dq5<=0:=by clear*-gd;omega
  have f21L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f22L:z<=0:=wxx zz
  have f23L:(-1)*e+v<=0:=by
   clear*-f23
   omega -splitDisjunctions
  have f24L:g+(-1)*r<=0:=by clear*-far;omega
  have f25L:(-1)*i+(-2)*r+w<=0:=by clear*-far;omega
  have f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f28L:(-1)*cr<=0:=wlx crn
  have f29L:(-1)*mark<=0:=wlE markn
  have f30L:(-1)*pure<=0:=wls puren
  have f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f50L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f51L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f53L:(-1)+u<=0\/(2)+(-1)*u<=0:=by clear*-;omega
  have f54L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0:=by clear*-;omega
  have f58L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f63L:(-12)+w<=0\/(13)+(-1)*w<=0:=by clear*-;omega
  have f64L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f65L:dq5<=0\/(1)+(-1)*dq5<=0:=by clear*-;omega
  have f67L:e<=0\/(1)+(-1)*e<=0:=by clear*-;omega
  have enonL:(-1)*e<=0:=by
   clear*-enon
   omega -splitDisjunctions
  have badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0:=by
   clear*-ii bi bn vn iv
   omega
  exact @qPC i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f28L f29L f30L f49L f50L f51L f53L f54L f57L f58L f63L f64L f65L f67L enonL badL iBitsL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:(-1)*v<=0:=wn9 vn
  have f5L:(-1)*r<=0:=wxQ rn
  have f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f7L:(-1)*a<=0:=wlr an
  have f8L:(-1)*z<=0:=wpn zn
  have f9L:(8)*dq0+(-1)*g<=0:=by clear*-gd;omega
  have f10L:(-8)*dq0+g<=0:=by clear*-gd;omega
  have f11L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f12L:(-1)+a+(-2)*dq1<=0:=by clear*-;omega
  have f13L:(-1)+(-2)*dq2+n<=0:=by clear*-;omega
  have f14L:(-1)+dq0+(-2)*dq3<=0:=by clear*-gd;omega
  have f15L:(1)+(-1)*dq0<=0:=by clear*-ge gd;omega
  have f16L:u<=0:=by clear*-near;omega
  have f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0:=by clear*-near;omega
  have f18L:(-1)*D+(2)*dq2<=0:=by clear*-near;omega
  have f20L:(-1)*cr<=0:=wlx crn
  have f21L:(-1)*mark<=0:=wlE markn
  have f22L:(-1)*pure<=0:=wls puren
  have f24L:(-1)*fer+(-1)*i<=0:=zg2 ferLo
  have f25L:(2)*dq4+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f27L:fer+(-1)*r<=0:=zgm ferHi
  have f31L:(1)+dq1<=0\/(-1)*dq1<=0:=by clear*-;omega
  have f32L:(1)+dq4<=0\/(-1)*dq4<=0:=by clear*-;omega
  have f33L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq1+(208)*dq3+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0:=by
   clear*-ii bi bn vn iv
   omega
  have dq1LoL:(-1)*a+(2)*dq1<=0:=by
   clear * -
   unfold dq1
   omega
  have dq4HiL:(-1)+(-2)*dq4+fer<=0:=by
   clear * -
   unfold dq4
   omega
  have dq4RemL:(2)*dq4+(-1)*fer<=0/\(-2)*dq4+fer<=0\/(1)+(2)*dq4+(-1)*fer<=0/\(-1)+(-2)*dq4+fer<=0:=by
   clear * -
   unfold dq4
   omega
  exact @qRy i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f20L f21L f22L f24L f25L f27L f31L f32L f33L badL iBitsL dq1LoL dq4HiL dq4RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have f26:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear*-cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear*-ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43:(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/(0<=6+(-k)\/(0<=(-8)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=(-e)\/(0<=(-2)+e\/(0<=11+(-w)\/(0<=(-13)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=2+(-a)\/(0<=(-4)+a\/0<=(-1)+pure)))))))))))))))):=by clear*-pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have gecase:0<g:=lt_of_lt_of_le (by decide:(0:ℤ)<4) ge
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f10L:(-1)*a<=0:=wlr an
  have f11L:(-1)*z<=0:=wpn zn
  have f12L:(8)*dq1+(-1)*g<=0:=by clear*-gd;omega
  have f13L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f14L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f16L:(-1)+(-1)*D<=0:=wpp lo
  have f17L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f18L:(2)*dq2+(-1)*u<=0:=by clear*-;omega
  have f19L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f21L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f23L:(-1)+dq1+(-2)*dq4<=0:=by clear*-gd;omega
  have f24L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f25L:z<=0:=wxx zz
  have f26L:(-1)*e+v<=0:=by
   clear*-f26
   omega -splitDisjunctions
  have f27L:a+(2)*g+(-1)*r+(-1)*w<=0:=by clear*-high;omega
  have f28L:(-1)*a+(-2)*g+r+w<=0:=by clear*-high;omega
  have f29L:(-1)*i+(-2)*r+(4)*v+w<=0:=by clear*-high;omega
  have f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0:=by clear*-high;omega
  have f31L:v<=0\/(1)+(-1)*a<=0:=by clear*-high ii iv vn;omega
  have f32L:v<=0\/(-1)+a<=0:=by clear*-high ii iv vn;omega
  have f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f37L:(-1)*cr<=0:=wlx crn
  have f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side8;omega -splitDisjunctions)))))))))
  have f39L:(-1)*mark<=0:=wlE markn
  have f40L:(-1)*pure<=0:=wls puren
  have f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0:=by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side12;omega -splitDisjunctions)))))))))))))
  have f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0:=by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side12;omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side13;omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side14;omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side15;omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side16;omega -splitDisjunctions)))))))))))))))))
  have f47L:(2)*dq6+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f48L:(-2)*dq6+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f65L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f66L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f67L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f68L:(-11)+w<=0\/(12)+(-1)*w<=0:=by clear*-;omega
  have f74L:(-2)+a<=0\/(3)+(-1)*a<=0:=by clear*-;omega
  have f75L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f76L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f79L:(-5)+k<=0\/(6)+(-1)*k<=0:=by clear*-;omega
  have f83L:(-6)+r<=0\/(7)+(-1)*r<=0:=by clear*-;omega
  have f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f89L:a<=0\/(1)+(-1)*a<=0:=by clear*-;omega
  have f90L:(-5)+r<=0\/(6)+(-1)*r<=0:=by clear*-;omega
  have f91L:b<=0\/(1)+(-1)*b<=0:=by clear*-;omega
  have f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0:=by clear*-;omega
  have f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0:=by clear*-;omega
  have f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0:=by clear*-;omega
  have f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0:=by clear*-;omega
  have f97L:(-16)+r<=0\/(17)+(-1)*r<=0:=by clear*-;omega
  have f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0:=by clear*-;omega
  have f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq4+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0:=by
   clear*-ii bi bn vn iv
   omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq6LoL:(2)*dq6+(-1)*fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6HiL:(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  exact @qHJ i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f35L f37L f38L f39L f40L f42L f43L f47L f48L f65L f66L f67L f68L f74L f75L f76L f79L f83L f84L f89L f90L f91L f92L f94L f95L f96L f97L f102L f103L gecaseL badL vBitsL dq2RemL dq3RemL dq6LoL dq6HiL dq6RemL
private noncomputable def qcB:Lean.RArray ugQ.Formula:=(qR 35 (qR 17 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0)))) (qR 11 (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))) (qR 14 (qR 13 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0)))) (qR 15 (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))) (qR 16 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))))))) (qR 26 (qR 21 (qR 19 (qR 18 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))))) (qR 23 (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0)))) (qR 24 (qF (qL (qM (-1) (qV 7)) (qN 0))) (qR 25 (qF (qL (qV 7) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0))))))) (qR 30 (qR 28 (qR 27 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 29 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0))))) (qR 32 (qR 31 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0)))) (qR 33 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 34 (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 52 (qR 43 (qR 39 (qR 37 (qR 36 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 29)) (qV 13)) (qM (-1) (qV 4))) (qN 0)))) (qR 38 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 29))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 29)) (qM (2) (qV 30))) (qN 0))))) (qR 41 (qR 40 (qF (qL (qA (qA (qN (-1)) (qV 29)) (qM (-2) (qV 30))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0)))) (qR 42 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 31))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0))))))) (qR 47 (qR 45 (qR 44 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0))))) (qR 46 (qF (qD (qL (qV 5) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 3)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 3))) (qN 0)))))) (qR 49 (qR 48 (qF (qD (qL (qV 30) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 30))) (qN 0)))) (qF (qD (qL (qA (qA (qA (qA (qN (1)) (qV 31)) (qM (3) (qV 0))) (qM (2) (qV 3))) (qM (-2) (qV 2))) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 31)) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (2) (qV 2))) (qN 0))))) (qR 50 (qF (qD (qL (qA (qN (2)) (qV 31)) (qN 0)) (qL (qA (qN (-1)) (qM (-1) (qV 31))) (qN 0)))) (qR 51 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))))) (qR 61 (qR 56 (qR 54 (qR 53 (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))) (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0))))) (qR 55 (qF (qD (qL (qA (qN (-3)) (qV 4)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0)))))) (qR 58 (qR 57 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0))))) (qR 59 (qF (qD (qL (qV 24) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 24))) (qN 0)))) (qR 60 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 26))) (qM (-21) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))))))) (qR 65 (qR 63 (qR 62 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))) (qR 64 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0))))) (qR 67 (qR 66 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))))) (qR 68 (qF (qD (qB (qL (qA (qA (qM (2) (qV 29)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 29)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 29))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 69 (qF (qD (qB (qL (qA (qM (-1) (qV 29)) (qM (2) (qV 30))) (qN 0)) (qL (qA (qV 29) (qM (-2) (qV 30))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 29))) (qM (2) (qV 30))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 29)) (qM (-2) (qV 30))) (qN 0))))) (qF (qD (qB (qL (qA (qA (qM (-1) (qV 14)) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qV 14) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (-1) (qV 14))) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))))))))))))
private noncomputable def qmj:ugQ.Proof:=(qS 43 (qT 13 3 0x4159054818) (qS 57 (qS 62 (qS 48 (qT 13 6 0x20c085041a205a028802) (qS 44 (qT 16 3 0x8058082e082c) (qS 45 (qS 53 (qT 20 18 0xc06a1505ad0058040603407d1005601076020520d03a0703801036098320d0303402421816168120b80205000) (qS 50 (qT 19 19 0xb419094350a85ad00b0681f4402b00876020a404140341d038380106c040d0801906830340481a058240216800) (qS 61 (qT 12 2 0x87a864) (qT 20 19 0x1287a1505ad00583407d100560107602052020500d03a0703801036020340d8320d030340241f816100080980221000)))) (qS 42 (qT 13 4 0x82a204902080c) (qS 53 (qT 19 19 0x221a8c82a0205ad00b008180d03e88056010ec04148341d038380106c0e0c834181a0242402c32038280307002) (qS 52 (qT 21 23 0x4381a0250d4680580d03e8201590e10400876008290041408708c4383e0341d00e0e00106c448340801901a0c034048438180340b02a0305a01004804) (qS 50 (qT 19 23 0xb419020341286ad00b0681f4302b00876020a404140082202040020781a0e81c1c00836200641a0c008151a0240d02c22030240217800) (qS 61 (qT 12 2 0x87a864) (qT 20 23 0x1287a08068d00583407d0c05601076020520205002044040400203c0d03a07038010360d8320d0300202a340241f8161100c100080980223000))))))))) (qS 44 (qT 16 3 0x8058082e082c) (qS 45 (qT 20 21 0xa85a680583007c94072080560087601052010500683a03838008360103422832068301a024128201281c068162d0080480431000) (qS 52 (qT 20 25 0xc4068680583007c940720805662082008760105201050310463103e0683a03838008363203422832068301a024128201281c31018068160a80c2d00804804) (qS 47 (qS 54 (qS 49 (qT 20 25 0x60620986c10068680586407cfc07200876010520405004044080400403c0683a038380083639032068300402a1a0241f8201f81c0280c470080b00442800) (qT 20 20 0x20620586c680586407cfc0720805600876010520683a038380083635032068301a0241f8201f81c0a80c470080b00446800)) (qS 49 (qS 55 (qT 13 4 0x83721b10b4810) (qT 20 24 0x3906e0c0624005ed00580107602052080502004e1004a080440803c0d03a0703801036138320d0300802a340221f8161c80e3180c10008098021d000)) (qS 55 (qT 13 4 0x83721b10b4810) (qT 20 18 0x2906e04062d00581005601076020520d03a07038010360b8320d030340221f8161480e2980c100080980225000)))) (qT 20 24 0x4a05e2d0680185ad00580c0560107602052020502504c1284802044168400203c0d03a07038010360d8320d0300202a340221f816100080980223000)))))) (qS 44 (qT 16 3 0x8058082e082c) (qS 61 (qT 20 21 0x2d07a6805880072080560087601052010500683a03838008360103406830400261a0221001e1001a06816228140a80c0480404000) (qT 20 21 0x1687ad00584c072100560107602052020500d03a0703801036020340d03026026340220981e0981a23816018141500c0d80211000)))))
private theorem qdM {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)*e<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:(-1)*r<=0) (f10L:(-1)*i+(-1)*k<=0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f12L:(-1)*a<=0) (f14L:(8)*dq1+(-1)*z<=0) (f15L:(-8)*dq1+z<=0) (f16L:k+(-1)*r+(-4)*u+w+z<=0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f18L:(-1)+(-1)*D<=0) (f19L:(-1)*D+(2)*dq2+(-1)*u<=0) (f21L:(-1)+(-2)*dq2+u<=0) (f22L:(-1)*a+(2)*dq3<=0) (f23L:(-1)+a+(-2)*dq3<=0) (f26L:(-15)+(-16)*dq5+g<=0) (f27L:(-1)*g<=0) (f28L:g<=0) (f29L:(-1)*i+(-1)*r+w<=0) (f32L:(-1)*M+(-1)*i<=0) (f33L:(-1)*cr<=0) (f34L:(-1)*mark<=0) (f35L:(-1)*pure<=0) (f37L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f38L:M+a+(-2)*fer+(-1)*sy<=0) (f39L:(2)*dq7+e+(-1)*fer<=0) (f40L:(-2)*dq7+(-1)*e+fer<=0) (f42L:(-1)*sy<=0) (f43L:(-1)+sy<=0) (f44L:(2)*dq8+fer+(-1)*r<=0) (f45L:(-1)+(-2)*dq8+(-1)*fer+r<=0) (f46L:(-1)*dq8+(2)*dq9<=0) (f47L:(-1)+dq8+(-2)*dq9<=0) (f48L:(-1)+M+(-2)*dq10+(-1)*w<=0) (f49L:(-1)*ch+(2)*dq10+w<=0) (f52L:(1)+dq0<=0\/(-1)*dq0<=0) (f54L:(1)+dq3<=0\/(-1)*dq3<=0) (f57L:(1)+dq5<=0\/(-1)*dq5<=0) (f61L:e<=0\/(1)+(-1)*e<=0) (f62L:(-1)+k<=0\/(2)+(-1)*k<=0) (f64L:dq9<=0\/(1)+(-1)*dq9<=0) (f67L:(1)+dq10+(3)*i+(2)*k+(-2)*v<=0\/(-1)*dq10+(-3)*i+(-2)*k+(2)*v<=0) (f70L:(2)+dq10<=0\/(-1)+(-1)*dq10<=0) (f72L:v<=0\/(1)+(-1)*v<=0) (f73L:i<=0\/(1)+(-1)*i<=0) (f74L:(1)+dq7<=0\/(-1)*dq7<=0) (f77L:k<=0\/(1)+(-1)*k<=0) (f82L:(-3)+r<=0\/(4)+(-1)*r<=0) (f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0) (f86L:dq0<=0\/(1)+(-1)*dq0<=0) (f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0) (f95L:dq3<=0\/(1)+(-1)*dq3<=0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(-21)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0) (bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0) (rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq7LoL:(2)*dq7+(-1)*fer<=0) (dq7HiL:(-1)+(-2)*dq7+fer<=0) (dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0) (dq8RemL:(2)*dq8+fer+(-1)*r<=0/\(-2)*dq8+(-1)*fer+r<=0\/(1)+(2)*dq8+fer+(-1)*r<=0/\(-1)+(-2)*dq8+(-1)*fer+r<=0) (dq9RemL:(-1)*dq8+(2)*dq9<=0/\dq8+(-2)*dq9<=0\/(1)+(-1)*dq8+(2)*dq9<=0/\(-1)+dq8+(-2)*dq9<=0) (dq10RemL:(-1)*M+(2)*dq10+w<=0/\M+(-2)*dq10+(-1)*w<=0\/(1)+(-1)*M+(2)*dq10+w<=0/\(-1)+M+(-2)*dq10+(-1)*w<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) qcB qmj ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,f7L⟩⟩⟩,⟨⟨⟨f8L,f9L⟩,⟨f10L,f11L⟩⟩,⟨⟨f12L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f21L,f22L⟩⟩,⟨⟨f23L,f26L⟩,⟨f27L,⟨f28L,f29L⟩⟩⟩⟩,⟨⟨⟨f32L,f33L⟩,⟨f34L,f35L⟩⟩,⟨⟨f37L,f38L⟩,⟨f39L,⟨f40L,f42L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f43L,f44L⟩,⟨f45L,f46L⟩⟩,⟨⟨f47L,f48L⟩,⟨f49L,f52L⟩⟩⟩,⟨⟨⟨f54L,f57L⟩,⟨f61L,f62L⟩⟩,⟨⟨f64L,f67L⟩,⟨f70L,⟨f72L,f73L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f74L,f77L⟩,⟨f82L,f84L⟩⟩,⟨⟨f86L,f92L⟩,⟨f95L,⟨badL,bBitsL⟩⟩⟩⟩,⟨⟨⟨rBitsL,dq2RemL⟩,⟨dq3RemL,dq7LoL⟩⟩,⟨⟨dq7HiL,dq7RemL⟩,⟨dq8RemL,⟨dq9RemL,dq10RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zYh:Lean.RArray ugQ.Formula:=(qR 37 (qR 18 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 13 (qR 11 (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))) (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 15 (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0)))) (qR 16 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))))) (qR 27 (qR 22 (qR 20 (qR 19 (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0)))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0))))) (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))))))) (qR 32 (qR 29 (qR 28 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qR 31 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0)))))) (qR 34 (qR 33 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 35 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 36 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 56 (qR 46 (qR 41 (qR 39 (qR 38 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0))))))))) (qR 40 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 43 (qR 42 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0)))) (qR 44 (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))) (qR 45 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))))))) (qR 51 (qR 48 (qR 47 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 49 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qR 50 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0))))))) (qR 53 (qR 52 (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qR 54 (qF (qD (qL (qA (qA (qN (-2)) (qM (-1) (qV 25))) (qV 10)) (qN 0)) (qL (qA (qA (qN (3)) (qV 25)) (qM (-1) (qV 10))) (qN 0)))) (qR 55 (qF (qD (qL (qA (qA (qA (qA (qN (-1)) (qM (-1) (qV 27))) (qV 29)) (qM (-1) (qV 5))) (qV 13)) (qN 0)) (qL (qA (qA (qA (qA (qN (2)) (qV 27)) (qM (-1) (qV 29))) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))))))) (qR 65 (qR 60 (qR 58 (qR 57 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0))))) (qR 59 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))))) (qR 62 (qR 61 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0)))))))))))) (qR 63 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 26))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qR 64 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))))))) (qR 70 (qR 67 (qR 66 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))) (qR 68 (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))) (qR 69 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)))))) (qR 72 (qR 71 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 73 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 74 (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def qm1:ugQ.Proof:=(qS 43 (qS 47 (qT 13 3 0x4179044812) (qS 54 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 50 (qS 56 (qS 53 (qT 20 28 0x2e06a2e0704c0644605a1805e030560187c03052018500304a2604621842030401383c0a83a0183806036030309c0284e01c0b818138160b814350102300c080080700614002) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0x1c80d0600e55806aa5032060178060aca208c00c3e00c148030a00304a01823282108060801383c0541d0060e00c06c4082c5a0141580989c0384081a0b40b03c0413201012004)))) (qT 21 26 0x2700e4b80701b03207c168240bc0305604c460061f0060a40185008c23072108270780a83a00c1c00c0d82d0600102e1701300c0889c0380b81805c0a0d40401f01814002))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0xd40d3f00e0800640c036020178020ac3408c0043e0341480d0a00104a224210041000d0780383a0041c0080d8020601f82c1a0141f8090340381f81a0340b05c0288e0100b004)))) (qT 20 22 0xd00723a0641406c0c05e020561308c0107c0c05206050230420d03c0703a01038020360b8320f030020223401c1f8101200a1000809802))) (qT 14 7 0x1064416a06c4148850611080c))) (qS 51 (qS 58 (qS 56 (qS 48 (qS 65 (qT 20 26 0x30822e0600e0740a06c1805e03056020920187c0104e0c046030401383c0a83a0183806036238300102e2082a9c0284e01c0b818138160b814350101400219800) (qS 38 (qT 13 5 0x84c83a223106082a) (qS 38 (qT 12 2 0x84c82a) (qS 38 (qT 20 26 0x2c84c030832e060370748c06c0c05e03056430920187c2184e618460303e1383c0a83a01838030300102e9c028060224e01c0b818138160b81435010140021f800) (qS 38 (qT 12 2 0x84c878) (qS 38 (qT 13 5 0x84c83340a901c80a) (qT 12 2 0x84c883))))))) (qS 49 (qT 13 3 0x41890c0820) (qS 46 (qT 20 24 0x7c05c9c0620606c1205e030560187c05078030461383c0a83a0183803036248300102e2182a9c028030224e01e0b818138160b81435010140021c800) (qS 55 (qT 20 26 0x3506e7e05c59074bc06c0405e010565d0921488c0087c2e84e01048760460103e0683c0383a00838010304702e1f82c34028020221a01c1f81a068160b00434800) (qS 52 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 19 23 0x1a01c8183418070040d818178082b0087c0208c1a0f01c1d008380206c0e0c83c180202e0c04c04088d00e0181803028420402c0109800)) (qS 26 (qT 12 3 0x83483082a) (qT 19 27 0xd40d234347e05c220cc281b0202f01056081240a230043e0204e020900a118081f0683c07074020e008181f82c6805008088d00e1f81a0d02c2203804040b004)))) (qT 17 12 0x1c34061ba00e020662013040602028081008070402830100802)))))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 25 0x35034fc038034198040d80605e0082b004230010f80683c01c1d0020e00206c010300fc160d00a0fc048010220d00e07e0680d02c0680e01c0511c0201600845800)))) (qT 20 20 0xd00720c0660406c0c05e020560208c0107c0d03c0703a01038020360b8320f030020223401c1f8100600e100080980223000))) (qS 48 (qT 20 25 0x2e0600c0740606c0c05e030560308a0187c08078030480303e1383c0a83a01838248300102e2182a9c028060224e01c0b818138160b81435010140021f800) (qS 49 (qT 13 3 0x41890c0820) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 56 (qS 46 (qT 20 26 0x7c05c9c0620c0740606c0c05e030560308a0187c08078030480303e1383c0a83a01838248300102e2182a9c028060224e01e0b818138160b81435010140021f800) (qS 55 (qT 19 26 0x1a8377e05cba0b4101d010360405e020ac021f00824010440207c1a0f01c1d0083802060ca0b8fc16340280404468070fc0d068165d01852020580249000) (qS 52 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 19 25 0x68072020d0601c0203a0206c080bc04158043e0104802088040f8341e0383a010700e0c83c180402e0c04c08088d00e0181803028420402c010a800)) (qS 26 (qT 12 3 0x83483082a) (qT 19 26 0x1a81a46868fc0b8101d068330206c080bc04158043e0104802088040f8341e0383a01070040c0fc16340280404468070fc0d068160d01c0a02804040b004)))) (qT 17 12 0x1c34061ba00e020662013040602028081008070402830100802)))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0xd40d3f00e004074068330081b0080bc010560043e004120020880103e0341e00e0e801070010300fc160d00a0fc048020220d00e07e0680d02c0680e0140511c0201600846800)))) (qT 20 23 0xd0072080740c0660406c0805e020560107c02048020440203e0d03c0703a010380b8320f0300202e040223401c1f8100600e0e0080980223000))))))) (qS 53 (qS 46 (qT 20 24 0x2e05c430660606c1205e030560187c26878030461383c0a83a0183803036030300102e9c028030224e01c0b818138160b814350102180c140021c800) (qT 14 3 0x185c81a8824)) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 13 4 0x41a41990f080c) (qS 52 (qT 21 25 0x960683901a0c01cab00d41205e0182b0061f0060a40185000c2104e0f015074018380181b00c0b881058b40282b01300c0889c0384081a0b40b03c0402400809000) (qT 19 22 0x44340b834400e4a419820360c05e040ac041f010230d03c0e074040e0101b1882ef005008089a00e0f0163f020520304c0113000))))) (qT 20 22 0x800720c05e020560107c0205201050010420d03c0703a01038020360b8320a0300202e28028020223401c050161f8100e0080980220000)))))) (qS 47 (qT 13 3 0x4179044812) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 20 17 0x900720c05e020560107c0d03c0703a010380d8320903020028020223401c040161f810100080980223000)) (qS 26 (qT 12 3 0x83483082a) (qS 56 (qS 49 (qT 18 20 0x90188605e04158087c1a0f0383a020e0d830360ab40280408920206807048181a05848144804010061c0089800) (qS 46 (qT 18 20 0xb01734062181781056021f0683c0e0e80838360c0d82ad00a010226807848181a05848144804010061c0089800) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 51 (qS 52 (qT 19 20 0x820d01819b902e318340c0bc04158043e0683c07074020e0e416340280204468070e40d06816030200c038180509804) (qS 55 (qT 19 20 0x6c0dd8c16bf02e0605e020ac021f0341e0383a01070c60b8fc16340280204468070fc0d06816630185602058024a000) (qT 17 12 0xc370e1a040cd00702013040602028081008070402830100802))) (qT 21 20 0x35033068170570681e05e0282b00a1f0410781183a0141c0d40b80d05904028028112080700d0342081625c080d4030290042f800))))) (qT 21 19 0x5a01c0510680605e0082b0021f00d0780383a0041c05a0b0680505a024008110680702d03406816024080d40200d00838000)))))))
private theorem zXA {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)+e<=0) (f6L:(2)*dq0+e+(-1)*r<=0) (f7L:(-2)*dq0+(-1)*e+r<=0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f9L:(-1)*a<=0) (f10L:(-1)*z<=0) (f11L:(-8)*dq1+g<=0) (f12L:k+(-1)*r+(-4)*u+w+z<=0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f14L:(-1)+(-1)*D<=0) (f15L:(-1)*D+(2)*dq2+(-1)*u<=0) (f16L:(-1)+(-2)*dq2+u<=0) (f17L:(-1)+a+(-2)*dq3<=0) (f18L:(4)*dq4+(-1)*u<=0) (f19L:(-3)+(-4)*dq4+u<=0) (f20L:(-1)+dq1+(-2)*dq5<=0) (f21L:(8)+(-1)*g<=0) (f22L:z<=0) (f23L:(-1)*e+v<=0) (f24L:g+(-1)*r<=0) (f25L:(-1)*i+(-2)*r+w<=0) (f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f27L:(-1)*M+(-1)*i<=0) (f28L:(-1)*cr<=0) (f29L:(-1)*mark<=0) (f30L:(-1)*pure<=0) (f32L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f33L:M+a+(-2)*fer+(-1)*sy<=0) (f34L:(-1)*fer+(-1)*i<=0) (f35L:(2)*dq6+e+(-1)*fer<=0) (f36L:(-2)*dq6+(-1)*e+fer<=0) (f37L:(-1)*sy<=0) (f38L:(-1)+sy<=0) (f39L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0) (f40L:(2)*dq7+fer+(-1)*r<=0) (f41L:(-1)+(-2)*dq7+(-1)*fer+r<=0) (f42L:(-1)+dq7+(-2)*dq8<=0) (f43L:(-1)+M+(-2)*dq9+(-1)*w<=0) (f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0) (f45L:(-1)*ch+(2)*dq9+w<=0) (f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f50L:(-2)+u<=0\/(3)+(-1)*u<=0) (f51L:(1)+dq3<=0\/(-1)*dq3<=0) (f53L:(-1)+u<=0\/(2)+(-1)*u<=0) (f54L:dq2<=0\/(1)+(-1)*dq2<=0) (f55L:(1)+dq6<=0\/(-1)*dq6<=0) (f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0) (f58L:v<=0\/(1)+(-1)*v<=0) (f60L:(-2)+(-1)*dq4+u<=0\/(3)+dq4+(-1)*u<=0) (f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer<=0\/(2)+dq6+(-1)*dq8+e+(-1)*fer<=0) (f63L:(-12)+w<=0\/(13)+(-1)*w<=0) (f64L:dq4<=0\/(1)+(-1)*dq4<=0) (f65L:dq5<=0\/(1)+(-1)*dq5<=0) (f70L:dq6<=0\/(1)+(-1)*dq6<=0) (gecaseL:(1)+(-1)*g<=0) (enonL:(-1)*e<=0) (cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0) (iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0) (bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0) (syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3LoL:(-1)*a+(2)*dq3<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq6LoL:(2)*dq6+(-1)*fer<=0) (dq6HiL:(-1)+(-2)*dq6+fer<=0) (dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0) (dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0) (dq8LoL:(-1)*dq7+(2)*dq8<=0) (dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zYh qm1 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f30L,f32L⟩⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f43L⟩,⟨f44L,⟨f45L,f49L⟩⟩⟩⟩,⟨⟨⟨f50L,f51L⟩,⟨f53L,⟨f54L,f55L⟩⟩⟩,⟨⟨f57L,f58L⟩,⟨f60L,⟨f62L,f63L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f64L,f65L⟩,⟨f70L,gecaseL⟩⟩,⟨⟨enonL,cPaidL⟩,⟨badL,⟨iBitsL,bBitsL⟩⟩⟩⟩,⟨⟨⟨syBitsL,dq2RemL⟩,⟨dq3LoL,⟨dq3RemL,dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨dq8LoL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zV3:Lean.RArray ugQ.Formula:=(qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 7 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0)))) (qR 11 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 14 (qR 13 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))) (qR 15 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qF (qL (qV 10) (qN 0))))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))) (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0)))) (qR 19 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 22 (qR 21 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 23 (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 25)) (qM (-1) (qV 5))) (qV 13)) (qN 0)))))) (qR 28 (qR 26 (qR 25 (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 26))) (qM (-1) (qV 6))) (qN 0)))) (qR 27 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 26))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))))) (qR 30 (qR 29 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0))))) (qR 31 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 22))) (qM (208) (qV 24))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qR 32 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qF (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)))))))))
private noncomputable def qno:ugQ.Proof:=(qS 27 (qT 13 3 0x40d902c80c) (qS 29 (qS 28 (qS 16 (qT 22 25 0x228200400e0280360141000283c0140d0050320140b82082a0460a002826014090820222d807a2801c4100688a0180b6050248100b60382280c196028330040ba00808000) (qT 20 24 0xb8208403808036010400083c01034010320102e0682a0382800826010241a0221201eb801c3401a5c01804814108100480e1200a030060400407002)) (qT 21 22 0x2700703303a1801b01810006078060340fc190180b84e054150280181307e09138044b001e9c00d0b00504e0242c00e3a4050d00205000832802)) (qS 28 (qS 16 (qT 22 24 0x92080200380280e8280360141000283c0140d00502e0820a81182800a098820222b807a4801c410068920180ae050288100ae0382480c1920282f0040b600810000) (qT 22 23 0x248206b00e00603a0600d8030400060f00303400c0b81382a02a0a0018261380882e01e9200709c01a4900600b8140d60400b80e0d40280500601001014002)) (qT 19 22 0x3401c0303a2006c08100081e0203401064080b86815070280204c02091a0112001ed00342005068090800e47014600206c0114000))))
private theorem qbP {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:(-1)*v<=0) (f3L:(-1)+i+v<=0) (f5L:(-1)*r<=0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f7L:(-1)*a<=0) (f8L:(-1)*z<=0) (f9L:(8)*dq0+(-1)*g<=0) (f10L:(-8)*dq0+g<=0) (f11L:k+(-1)*r+(-4)*u+w+z<=0) (f12L:(-1)+a+(-2)*dq1<=0) (f13L:(-1)+(-2)*dq2+n<=0) (f14L:(-1)+dq0+(-2)*dq3<=0) (f15L:(1)+(-1)*dq0<=0) (f16L:u<=0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0) (f18L:(-1)*D+(2)*dq2<=0) (f19L:(-1)*M+(-1)*i<=0) (f20L:(-1)*cr<=0) (f21L:(-1)*mark<=0) (f22L:(-1)*pure<=0) (f24L:(-1)*fer+(-1)*i<=0) (f26L:(-2)*dq4+(-1)*e+fer<=0) (f27L:fer+(-1)*r<=0) (f28L:(-1)+M+(-2)*dq5+(-1)*w<=0) (f29L:(-1)*ch+(2)*dq5+w<=0) (f31L:(1)+dq1<=0\/(-1)*dq1<=0) (f33L:dq2<=0\/(1)+(-1)*dq2<=0) (f35L:(1)+dq5<=0\/(-1)*dq5<=0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq1+(208)*dq3+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0) (vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0) (dq4LoL:(2)*dq4+(-1)*fer<=0):False:=by
 exact ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) zV3 qno ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f19L,f20L⟩⟩,⟨⟨f21L,f22L⟩,⟨f24L,f26L⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,f31L⟩⟩,⟨⟨f33L,f35L⟩,⟨badL,⟨vBitsL,dq4LoL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zZX:Lean.RArray ugQ.Formula:=(qR 51 (qR 25 (qR 12 (qR 6 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))))) (qR 9 (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 11 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 18 (qR 15 (qR 13 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 21 (qR 19 (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 23 (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))) (qR 24 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))))))) (qR 38 (qR 31 (qR 28 (qR 26 (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))) (qR 27 (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))))) (qR 29 (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0))) (qR 30 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0))))))) (qR 34 (qR 32 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qR 33 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 36 (qR 35 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qF (qL (qM (-1) (qV 18)) (qN 0)))) (qR 37 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0))))))))))))))))))) (qR 44 (qR 41 (qR 39 (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))) (qR 40 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))))) (qR 42 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 43 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))))) (qR 47 (qR 45 (qF (qL (qM (-1) (qV 15)) (qN 0))) (qR 46 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0)))))))))) (qR 49 (qR 48 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qA (qA (qN (-1)) (qM (2) (qV 7))) (qV 0)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))) (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)))) (qR 50 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))))))))) (qR 76 (qR 63 (qR 57 (qR 54 (qR 52 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qR 53 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))))) (qR 55 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qR 56 (qF (qD (qL (qA (qN (1)) (qV 29)) (qN 0)) (qL (qM (-1) (qV 29)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))))) (qR 60 (qR 58 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qR 59 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0)))))) (qR 61 (qF (qD (qL (qA (qN (-3)) (qV 27)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 27))) (qN 0)))) (qR 62 (qF (qD (qL (qA (qN (-1)) (qV 22)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))))))) (qR 69 (qR 66 (qR 64 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qR 65 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 12) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 12))) (qN 0)))))) (qR 67 (qF (qD (qL (qA (qN (-3)) (qV 28)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 28))) (qN 0)))) (qR 68 (qF (qD (qL (qA (qN (-1)) (qV 29)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 29))) (qN 0)))) (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0))))))) (qR 72 (qR 70 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qR 71 (qF (qD (qL (qV 29) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 29))) (qN 0)))) (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))))) (qR 74 (qR 73 (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0))))) (qR 75 (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0))))))))) (qR 89 (qR 82 (qR 79 (qR 77 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qR 78 (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))))) (qR 80 (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0)))) (qR 81 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-8)) (qV 28)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 28))) (qN 0))))))) (qR 85 (qR 83 (qF (qD (qL (qA (qN (-8)) (qV 10)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 10))) (qN 0)))) (qR 84 (qF (qD (qL (qA (qN (-15)) (qV 16)) (qN 0)) (qL (qA (qN (16)) (qM (-1) (qV 16))) (qN 0)))) (qF (qD (qL (qA (qN (-8)) (qV 21)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 21))) (qN 0)))))) (qR 87 (qR 86 (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0))))) (qR 88 (qF (qD (qL (qA (qN (-7)) (qV 28)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 28))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 29)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 29))) (qN 0)))))))) (qR 95 (qR 92 (qR 90 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qR 91 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 25))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))))) (qR 93 (qF (qD (qB (qL (qV 5) (qN 0)) (qL (qM (-1) (qV 5)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 5)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0))))) (qR 94 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))))) (qR 98 (qR 96 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 97 (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 25))) (qV 7)) (qN 0))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))))) (qR 100 (qR 99 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 101 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def xhB:ugQ.Proof:=(qT 16 14 0x8072187e508a1832302c4026101c1016181408122810280c20060802)
private noncomputable def qDE:ugQ.Proof:=(qT 17 9 0x1807a143f2422810702832180c0a0509020380c)
private noncomputable def zUl:ugQ.Proof:=(qT 17 10 0x300f4908a041c0a0c86030281424080e03050102806)
private noncomputable def xgm:ugQ.Proof:=(qT 16 14 0x8072285e508a1832302c4026101c1016181408122810180838060802)
private noncomputable def xUv:ugQ.Proof:=(qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c84540b102080c) (qT 12 2 0x85c85e)))
private noncomputable def FgU:ugQ.Proof:=(qS 101 (qS 67 (qS 71 (qS 75 (qT 13 4 0x84b224902080c) (qT 14 7 0x1096423a086432c862215080e)) (qS 47 (qT 14 4 0x217a08c4190860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 xgm (qS 62 (qS 58 (qS 72 (qS 63 (qT 15 13 0x187e80e8a17a84518326058407080b18141024a0410030802) (qT 20 26 0x1e07e04890800749c0721208e0608c18070220920306a090c2018b4030580304e138480a84601842018329c02a4e0220c81c1381a0c816358120300a0100614802)) (qT 15 13 0x189080e8a17a84518326058407080b081250206021c030802)) (qS 61 (qS 59 (qT 19 25 0x35876fc0e8182381046050708c074bc2480835030c201168041600827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qS 63 (qT 17 8 0x143f0a1da00f4105e2045020e040342010) (qT 22 25 0x3487ed601e87e0740cc1f00608e0082304603a1922480106a00c308008b40041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004))) (qT 16 10 0x807a185e308a0836083210180814181008082806))) (qT 16 9 0x287c385e908a08382832302c481028082806))) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 63 (qS 57 xhB (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 20 27 0x2e088800749c0720305e1208e0608c1808a0f0700306a018b4090520304e138480a84601842018329c02a048284e0220c81c1381a0c816358120c01001006148021e000)) (qS 59 (qT 19 25 0x35876fc0e80417830470208c0a0e1180e978490106a06184022d00827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qS 46 (qT 14 4 0x217208c4190860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qS 61 (qT 16 11 0x807a0844085c0876108e208c1064086008520834101a) qDE) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qS 61 (qT 21 26 0x2f00f4008441042e0061d8fc0e80105e0a8470802308e0740106a0045a03c1900f0c00a8520082701a1200708c0a8380101a07e0b868054040280d01007e0786b0340b004) qDE))))))))) xUv)))))) (qS 57 (qT 21 27 0x6701c8080fc0505e0f04702823050114280700283500a2d01e0a40504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090500407e00c31802) (qS 92 (qS 62 (qS 58 (qT 20 26 0x8c0749c0721987e0305e1208e0608c180701a8920306a090c2018b40304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 46 (qT 14 4 0x217208c4190860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c8b8) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 19 24 0xcd0b9f81d1903e3387e021960822808424703a020d41a300045a010620d0900e1180421010406a0687e0bb101604028340407e07808080b004) (qT 12 2 0x85c85e))))))) (qT 16 9 0x287c38b8908a08382832302c481028082806)) (qS 77 (qS 62 (qS 58 (qT 20 27 0x800742e0b99c0721e07e0305e5608e8e08c0f0700306a018b444064220602b0520304e138480a84601842018329c02a048284e0220c81c1381a0c816358120100614802) (qS 61 (qT 22 26 0xd601e87e0740cc1f0688b90d21f80105e33c2399408c11c0e80106a0022d0c9064192180678520041380684800e118008420d40d01f82e0d00a8040280680801f81e1c60680b004) zUl)) (qS 58 (qT 21 26 0x2600e82e87c0a05cc101c8200fc0505e0f0470282300a0d4028b4078290141384109011846014210920c8880590402a0a014208088570382081a15c0b1920485e00c2d802) (qS 61 (qT 22 26 0xd601e87e074198268688b90d21f80105e33c2399408c11c0e80106a0022d0c9064192180678520041380684800e118008420d40d01f82e0d00a8370280680801f81e1c60680b004) (qT 17 10 0x300f4287c4845020e05064301824080e03050102806)))) (qS 58 (qT 20 27 0x8c0741809a268b99c0721987e0305e4708e7008c0306a018b4350641a860238520304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120700616002) (qS 95 (qT 21 26 0xcd17d7a0747284d00c1782411c0608cb404519c0e8060d4018b40482900c138270900a84600c210d60e0d90645e82e4e015138080bd03c1381a5a0080f4030dc01021004) (qT 16 10 0x28be509a908a08382832302c4810380c28082806))))))))))))) (qT 13 3 0x4219108864)) (qS 76 (qS 75 (qT 13 4 0x84b224902080c) (qT 13 6 0x212d09884221890a880e)) (qS 47 (qT 14 4 0x21790ca8230860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 xgm (qS 58 (qS 63 (qT 15 13 0x187e80e8a17a84518326058407080b18141024a0410030802) (qS 64 (qS 72 (qT 22 26 0x582429008007a1f84c0720182600208c0201c01a03a0b62480106a00c308008b40041600104e01a12003846002108140340040c00982e5f00a80c0240680880981e0be0680b012) (qT 15 13 0x189080e8a17a84518326058407080b081250206021c030802)) (qT 22 24 0x9c02002287e4d01d1380720302600c08c0c01c0238920181a8060c200c2d02704805411803042018100168322700882601c098058108141c60480600a0700182f802))) (qS 59 (qS 61 (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c85e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c42f422a058810) (qT 22 26 0xce1733007a00a1d87e07400c178cc0ca6682300808a0201c04703a0041a8008b41981803385001a12003846002108348400ca0d01f82e0d00a81a02007e0786c81a0100400b004)))))) (qT 16 8 0x807a0876085e108a0832101808140810)) (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c85e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c42f422a058810) (qS 61 (qT 16 15 0x807a085c0876085e20ca408c108a1060085008400834101a081008080806) (qT 16 10 0x807a185e308a0836083210180814181008082806)))))))))) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 57 (qT 16 14 0x8072508a1832302c4026101c1016181408122810280c180838060802) (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qS 59 (qS 63 (qS 58 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 20 27 0x4844800742e05c9c0720305e56098440ca8e08c180700306a018b4220602b0520304e138480a84601842018329c02a4e0220c81c1381a0c8163581201006148021e000) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qT 20 27 0x18448c0742685c9c0720305e47098350ca7008c180700306a018b41a860238520304e138480a846060320902c9c02a4e0220f81c1381a0f81637012070061600219800))))))))) (qT 20 26 0x7e074358763305c0105e640985e0cabe08c050704703a0106a008b42f060320520104e068480384600842008321f82e3402a018281a0201f81e0681a0b00434800)) (qT 19 27 0x681f8803b1a05c680e404179904c2c0cab4118141c0a81d0106a0116858180c8290104e0d0900e1180421008320d05cd00a80c141a0220d03c1a068640901802)) (qS 61 (qS 77 (qS 58 (qT 15 11 0x101d0c3b208a20384058409101020186021c030802) (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 16 11 0x844807a0876085c109810ca208c086008520834101a) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 22 26 0xd21107e07419826b5807a1a21700105e33c260c90ca6502304703a0041a8008b4192180678520041380684800e118008420d40d01f82e0d00a8370280680801f81e1c60680b004) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qS 38 (qT 12 2 0x84c800) (qS 38 (qT 22 26 0xd2130008441f81d06609ad601e86885c004178cf0983243299408c11c0e80106a0022d06486019e1480104e01a120038460d40d01f82e0d00a8370280680801f81e1c60680b004) (qS 38 (qT 12 2 0x84c806) (qS 38 (qT 12 2 0x84c83a) (qS 38 (qT 16 15 0x84c2074109a807a105c209820ca408c106010520834082e0828081e101a) (qS 38 (qT 20 23 0x1f84c00844b807a030760d05c0105e060980208c4703a0106a008b4030520104e068480384604838020343402a040281a0201d81a0b0041e000) (qS 38 (qT 14 7 0x84c2171098432a08c2180852) (qS 38 (qT 13 4 0x426422902080c) (qS 38 (qT 12 2 0x84c85c) (qS 38 (qT 12 2 0x84c80c) (qS 38 (qT 12 2 0x84c876) (qS 38 (qT 16 12 0x84c109a807a085c109810ca208c0860085208340828101a) (qS 38 (qT 12 2 0x84c82c) (qS 38 (qT 15 3 0x213203d081a) (qS 38 (qT 16 11 0x84c807a0876085c109810ca208c086008520834101a) (qS 38 (qT 13 3 0x2132134828) (qT 21 26 0xd098008443f03a5e01e8030ec2085c0082f0542601e1942008c2381d0041a80116807860054290041380708c0a8380101a07e0b868054040280d01007e0786b0340b004)))))))))))))))))))))))))) (qS 58 (qT 20 25 0xac0741009a1f8760405c68072040980408c0206a010b4020520d048070460104202040020320202c6802a340221e01c0d01a1e0162e8120e8083a80618802) (qT 21 26 0xfc0e80809aa403d06e170020bc0909801865020230890740106a0045a006180090a40104e0342400e118010840b0380101907e0b8680541a0200fc0f0be068050100b004))) zUl)) xUv)))))))))))
private noncomputable def zbY:ugQ.Proof:=(qT 13 3 0x42010f482a)
private noncomputable def FRg:ugQ.Proof:=(qS 66 (qS 69 (qS 70 (qS 63 (qS 57 xhB (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 20 27 0x2e088800749c0721e08c0608a0f0700306a018b41206609062030580304e138480a84601842018329c02a048284e0220c81c1381a0c816358120301001006148021e000)) (qS 61 (qS 59 (qT 19 25 0x35876fc0e82823028384603a64124041a8045a06066060c4041600827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qT 23 26 0x52c3b70007a1f80e828a1f80a0460da08a11c0740081a80085a00c06600c0c40081600102700d04800e08c0041081ac1c00403407e05c1a00a80401403402007e03c3b406836808016004)) qDE))) (qS 47 (qS 75 (qT 13 4 0x84b224902080c) (qS 57 (qT 21 27 0x6701c8190bc0407e050450a01c00a0d4028b40283300a1880a0b00504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090140407e00c31802) (qS 55 (qT 14 4 0x81b90662188856) (qS 58 (qT 20 25 0x8c0740606e9c0720905e1987e18070238920306a018b4030580304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qS 62 (qT 22 24 0xcc1f35807a1f81d00206e00c1783487e1180e8678920041a8008b40041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qS 92 (qT 16 9 0x38b8287c908a08382832302c481028082806) (qT 23 25 0xa58b9e500f49d81d00503707509601e0bc01e1f8b181d00506a0051680141600282702084802308c00a1081981c00a03413b05c4100a80a01408202013b03c4160681d407037004))) zUl))))) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 xgm (qS 58 (qT 20 26 0x8c0749c0721987e1e08c18070238920306a018b41206609062030580304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qS 62 (qT 22 25 0x3307cd601e87e0740d21f80a08c1180e8678920041a8008b4018198030620041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qT 16 9 0x287c385e908a08382832302c481028082806)) (qT 16 10 0x807a185e308a0836083210180814181008082806)))) (qS 47 (qT 13 6 0x10bc87e84540b102080c) (qS 68 (qS 75 (qT 13 4 0x84b224902080c) (qS 57 (qT 16 12 0x807228881832302c4026101c101618140812180838060802) (qS 46 (qS 55 (qT 14 4 0x81b90662188856) (qS 62 (qS 58 (qT 20 25 0x8c0740606e0905c9c0720305e1987e18070238920306a018b40304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qT 22 24 0xd601e87e0740cc1f00206e00c1700105e0d21f84603a19e2480106a0022d00104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qT 16 8 0x807a1888083608321018081408082806))) (qT 15 8 0x50f9222041c2832605840294042806))) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 13 4 0x42e425911080e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 3 0x217111102c) (qT 12 2 0x85c85e)))))))) (qS 57 (qT 21 27 0x6701c80a0bc0407e19046028228500e00506a0145a0781981e0c40504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090140407e00c31802) (qS 77 (qS 58 (qT 20 27 0x800749c0722e0880305e1e07e1e08c0608a0f0700306a018b412066090620304e138480a84601842018329c02a048284e0220c81c1381a0c81635812030100100614802) (qS 61 (qT 22 26 0xd601e87e074198268688880041783487e0282300208a11c0e80106a0022d00606600c1880104e01a120038460021083503407e0b83402a0dc0a01a02007e0787181a0040400b004) zUl)) (qS 58 (qT 20 27 0x8c0741809a9c072268880305e1987e1e08c0608a0306a018b412066090620304e138480a84601842060320902c9c02a4e0220f81c1381a0f81637012030100700616002) (qS 95 (qT 21 26 0xcd17d7a0747284d00c1783c1195608a3381d00c1a803168120660483100c138270900a84600c210d60e0d90645e82e4e015138080bd03c1381a558080f4030dc01021004) (qT 16 10 0x28be509a908a08382832302c4810380c28082806)))))))))))) FgU) (qS 71 (qT 13 6 0x211d08a84221890a880e) (qS 70 (qS 61 (qS 57 (qT 20 27 0x7c0721e08c4708a180700306a018b41206609062030580304e138480a84601842060320902c9c02a3e0264e0200f81c1381a0f816370122380e2680a070061600219800) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qT 18 27 0xd83ed01ca807a28231c08a180e8106a022d060660c18810580413868480e1180842080d0f0301a0bb402a100a1a0221a078b81a32048e00e06008c800))))) (qS 64 zbY (qT 20 23 0x800801408c100700206a010b40c06606062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000))) (qS 57 (qT 20 27 0x7c0720608c1208e3508a180700306a090c2018b4030580304e138480a84601842060320902c9c02a3e0264e0200f81c1381a0f816370121a80e1d80a070061600219800) (qS 61 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qS 58 (qT 18 27 0x24074a01eb407208230608e7c228106a0c30808b404160104e1a12038460210820340c0c3402a100a1a0220a070b81a0a05910123e038d80a18008c800) (qT 20 25 0xfc0746483e6807a0408c0608e8c03a0206a030c2010b4008580084e0d04807046010420184005834020303f02e6802a08028340203f01e1a01a1600403000))))) (qS 64 zbY (qS 79 (qT 22 25 0x7809ed00200280841001c00806a0102d0080660601880805802013834048070118040420d60d81e0320f0098d002003c0700f01603805085812020028b40060b600836000) (qT 19 26 0x1804f0a084200e0081a8085a020660c0c40816010270d0480e08c041080c1c1103608064180bb4015180223804018078680d1c8120a014a0018340111000)))))))) (qS 67 (qT 13 3 0x4219108866) (qS 69 (qS 61 (qS 57 (qT 16 14 0x8072508a1832302c4026101c1016181408122810280c180838060802) (qT 21 27 0x1301ca900f41908a010431d0210100e01b03a008350022d0740c01d85a0ec2801a1200708c008420f4200500d01305c3402a060120680881303c2f81a0440a02c048190200b80c)) zUl) (qS 61 (qS 72 (qS 76 (qT 20 24 0x76098c807a5708a04086100701003a0206a0d8c4010b41e85a2d8541e8500d0480704601042208400b8346802a340202601a110141f8122b80e09802) (qT 20 23 0x40980d890c807a5708a04086100700206a020c2010b40d0480704601042020400b834100306802a340202601a1f8122b80e1d80a098021e800)) (qS 93 (qT 21 23 0xb62e8251219007a040432b8210400e01c03a020350082d0ae0c02d8500d02403811804084318400b81a0100c1a0054680202600d0fc048260040f800) (qS 46 (qT 13 3 0x2172108860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 20 24 0x2485cc807a4508a04086120841003a0206a010b4090600585a058500d0480704601042078400b8346802a08028340202601a1f8122280e0980219000) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 22 22 0x2c4170140860f40e80a06a0142d00505a0141404104808c1180504203c1000483808c0d0130304000b20802a0a00a1040201040689d8120be0087d000) (qT 12 2 0x85c8bb)))))))) (qS 64 zbY (qS 78 (qT 22 23 0xc809c9c0200300700181a8030b4018198030620061680185009c1201504600c108078400b20d80a0322700801901a0160505e812018028820060720082d800) (qS 88 (qS 79 (qT 22 26 0x630278320b0ac0270280700141a8028b40781980f0620141600504e0821201184600a1082d8324100a8c60262080803181c0d60603181608e050678120140283b0060c200807000) (qS 71 (qT 18 27 0xe08ed027a60b0201c0106a022d140662818810581c150104e1a12038460210830381c0d868321a0bb402a68088681e1a0684814320487006060084000) (qS 84 (qT 18 28 0x4c2a0508ed02788070041a808b40419808620416028520413868480e11808420c0e070361a0c8682ed00a9a0221a078681a12050c812260407006060084000) (qS 82 (qT 20 27 0x800a4560a89c09e1e0b00f0700306a018b41206609062030580304e138480a84601842018329c02a048284e0220c81c1381a0c816358122b00e2e00a01006148021e000) (qS 85 (qT 24 26 0xe500aa2760a40750a80320b00bd83a00506a0028b401e06600f06200505800504e02084801184600284203303800a0340a583009d82e82c02a01402808202009d81e10581a03a80e037004007800) (qT 20 23 0x800aa140b0100700206a010b40c06606062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000)))))) (qS 84 (qS 82 (qS 76 (qS 86 (qT 16 10 0x30ac809c08360832101808141810180c08082806) (qS 81 (qT 13 6 0x21450ac84c21890a880e) (qS 79 (qT 20 27 0x6409e440a222098060b0180700306a0e0c4018b4220601b05a030541b050138480a846018421e040018329c02a320264e0200c81c1381a0c81619814358120100614802) (qT 20 27 0x9c09e470a222098800a4180700306a0e0c4018b403066220601b05a030541b050138480a846018421e040018329c02a4e0220c81c1381a0c81619814358120100614802)))) (qS 79 (qT 22 27 0x19c09e078260280a80282c2e009c0a01c00506a00a2d00505803c1480504e0821201184600a108308324100a8ce0262080803381c0ee0603381609a050688120500403f0060c600804000) (qT 20 25 0xd009e080985c0a4080b040080200700406a040c2020b41a0480e04602042040401f836040320302eb002a680220301e1601a3d8120400a580061180222000))) (qT 20 24 0x7e0a4780a8020b0080700106a008b40085a008500684803846008420184035836008321f82e3402a1a0201f81e0681a3c0103b00c02808918060b004)) (qS 81 (qS 71 (qT 13 6 0x211d0a285421890a880e) (qS 85 (qT 21 24 0x8005503023878150040b0010350183080216802058010270341200e08c0104200c1c0100d020060e802a040140d00803a0341f8120f00704c0281300419000) (qT 20 23 0x800aa0c0a2040b0100700206a010b406062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000))) (qS 79 (qT 20 25 0x6409e440a8060b0180700306a018b40185a01850138480a8460184204840018329c02a320264e0200c81c1381a0c816358122200e2500a010061480219800) (qS 82 (qT 20 26 0x800a49c09e030a2440a8180700306a018b4030660185a01850138480a8460184204840018329c02a4e0220c81c1381a0c816358122200e2500a010061480219800) (qS 85 (qT 23 26 0x35805507e0a418e14400c2a02241d00106a0011680041983183003205a0640a001a12001c230008420660800d40d00141801f82e7180540100a00d01001f81e0e303400603805802001800) (qT 20 23 0xe00aa300700606a030b406066030620185a01850270481504603042078402c8360a032c802a9c0201901a058145e8120600a820061c8022d800)))))))))))))
private noncomputable def xVZ:ugQ.Proof:=(qS 64 zbY (qT 22 23 0x2a00801942f95a09a0482381c0b80481a8090b404819809062024148750480fc118090420481002c8381dc0c8900309600a9d402012c0691b81215600834000))
private noncomputable def FA2:ugQ.Proof:=(qS 71 (qS 101 (qS 67 (qT 14 7 0x2086432d08e22e08922188854) (qS 61 (qT 23 25 0x6b007a65010c3f01d04605c00183a0040d40042d0c90320c90600cb0b41961400682400704600208419e1003501a08e03007e05c1a00a80401403402007e03c38c0680b002001800) (qS 64 zbY (qS 78 (qT 23 23 0x960273a80400120cb1330740481a80485a0090620090b40121403a82403f04601208405a1001041c0240360be0641200a0ea01004b01a23702414c0282ac01047800) (qS 84 (qS 79 (qT 17 15 0x20278a151809c145c060e830644026080e0c060202c0812140806020700c0802) (qT 21 27 0x1a02791e1511809c010659162e0320740206a0085a004188010b4008500682401c118020840284018c1b04a0c81a05c6802a040140d00881a03c160180c80911e0413800c03002)) (qS 81 (qT 13 6 0x21450a884721890a880e) (qS 79 (qT 20 27 0x6409e030a2440a8030cb0c03a0306a018b40185a01850138480a8460184204840018329c02a0c028320264e0200c81c1381a0c816358122200e2500a010061480219800) (qS 82 (qT 20 27 0x800a49c09e030a2440a8030cb0c03a0306a018b40185a01850138480a8460184204840018329c02a0c0284e0220c81c1381a0c816358122200e2500a010061480219800) (qS 85 (qT 23 26 0x35805507e0a418e14400c2a0008658448b80020d40022d03183003205a0640a001a12001c230008420660800d40d02381801f82e7180540100a00d01001f81e0e303400603805802001800) (qT 22 23 0x2a00aa04832c9983a0481a8090b40241880485a012140750480fc1180904205a100208380900d85f0329600a8480287500804b01a46e0485300a15600847800)))))))))) (qS 69 (qS 46 (qT 13 4 0x42e42391248c4) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c8b8) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c84522e2058810) (qS 61 (qT 22 25 0x35807a0ce170cc08e1f81d00208c2b02e00183a1922480106a0022d0660540ce1400684800e118008420d21003503411c0c01f82e0d00a8040280680801f81e1c60680b004) (qT 17 10 0x300f4908a1c5c0a0e810702832180c1204050102806))))))) (qS 66 (qT 13 6 0x210908a84721890a880e) (qS 67 (qT 13 3 0x4219108866) (qS 64 (qT 24 25 0xd600803280861920ca0fc07408c0b800183a00206a0010b40c906006585a06585000d04800704600104206784006a03408e03003f02e71802a00802803402003f01e0e301a016004001800) (qS 78 (qT 23 23 0x960273a804009983a0240d40242d0090330090620090b40121403a82403f04601208405a1001041c0240360be0641200a0ea01004b01a23702414c0282ac01047800) (qS 79 (qT 23 26 0x16404f26809c8201001b20e8050350050b40140cc0141880142d00285008209008c1180282100c8400980640a00a0b20131040200b20381340602c80b0ca0120140141880182e001010800) (qS 87 (qT 20 27 0x4f0ae3409ea009c4a08e240b80c83a0106a008b4010662806201058250540104e0684803846008421a0360a8320682e3402a040281a0220681e0d8180c8125300601802) (qS 88 (qT 13 3 0x42c115c866) (qS 82 (qT 20 26 0x800a48e0b09c09e440ca1d03a0306a018b4220601285a12850138480a8460184215840018329c02a0c0284e0220c81c1381a0c816358120300a010061480208800) (qS 85 (qT 23 25 0x6800aa0fc1486082c0600650400b80020d40022d03003003085a0610a001a12001c230008420630800060d819c1a04103003f05cdd00a80201401a02003f03c1ba06805802001800) (qT 22 23 0x2a00aa2660e81206a0242d0120660241880485a012140750480fc1180904205a100208380900d85f0329600a8480287500804b01a46e0485300a15600847800)))))))))))) (qS 77 (qS 69 (qS 61 (qS 59 (qT 19 25 0x358760c11df81d01046430b805074bc2480835008b4020b00c1480827068480708c021080419470303f05cd00a820141a0203f03c1a068580234800) (qS 63 (qT 17 8 0x143f0a1da00f4408a085c020e040342010) (qS 62 (qT 22 25 0x3307c1de1fb5807a0182387e074008230648920041a8008b4004160030520041380684800e118008420d40d00403007e0b83402a0100a01a02007e0787181a10c0200b004) (qT 16 9 0x287c908a38b808382832302c481028082806)))) (qT 17 10 0x300f4908a1c5c0a0e810702832180c1204050102806)) (qS 61 (qT 22 26 0xd601e8c908a1982680608e1f81d00208c0041a8030c20022d0010580041380684800e118008420d40d04703007e0b83402a0dc0a01a02007e0787181a1920381e80a02c01034800) (qS 64 zbY (qS 79 (qS 83 (qT 22 23 0x320a6d002012208e0e81a8910c20102d03a0660741883a0580e8138340480701180404203a0e0078361500c8220300800a0d00201f80480300a09800832000) (qS 78 (qT 23 18 0x15c04e0120a6ea01002680e80485a07504807e08c02410810c1c0240360a40641200a0ea01005701a2370241540282ac01059000) (qT 22 27 0x13409c59027a080800642383003a0141a80c8c200a2d00506600a1880505801413820848046118028420980c8140282c8098820200b2070268180b205865012014028310060b80080e800))) (qS 62 (qS 87 (qS 85 (qT 23 27 0x1c802a9d404f05a08e09e0740481a8168610090b40240cc0241880902c01204e0ea0900fc1180482102d8380bd06c0ac0c83a81773802a0900507500883a80f0e701a1c20241b40280d801092000) (qT 21 23 0x6002a83c15c3403a0303500c2d00c0cc120620302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)) (qS 88 (qT 13 3 0x42c115c866) (qS 82 (qT 20 27 0x800a4060b0440ae9c09e5608e0783a0306a2b0c2018b422060030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358120300a01006148021e000) (qS 100 (qS 81 (qS 85 (qT 23 25 0x5000aa1f81480102c0060470290b80040d40042d00102c00605200409c0341200382300104202307003a0d80201a05403007e05cba00a80401403402007e03c1740680b002003000) (qT 21 23 0x6002a848144120c9060580d00e80c0d4030b40302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)) (qS 85 (qT 23 26 0x3580550ca0a20fc1480cc1f06784700106a0431840022d0008330648600020b01181480082700684800708c0021081a81a04703003f05ce300a80201401a02003f03c1c606805802034800) (qT 22 24 0xa802a8090c91682388303a0481a82d0c20242d0120660481601204e1d41203f046024108208380900d85f0329600a8480287500804b01a46e0485300a1560085e000))) (qS 85 (qT 23 26 0x3580550648c80fc1480082c06485703307c19e11c0041a810c610008b40020b01181480082700684800708c0021081a81a04703003f05ce300a80201401a02003f03c1c606805802034800) (qT 22 24 0xa802a85a08e20c0e81206a0b4308090b4048198090620481601204e1d41203f046024108208380900d85f0329600a8480287500804b01a46e0485300a1560085e000)))))) (qT 22 27 0x6507c2a02783c08e0642e00c06a0182d00c0660181880c0580781480c04e1381202a046018108238381340c88a0300540ba7002a0c00a0540223900801501e138068b28120ba00831000)))))) (qS 69 (qS 95 (qT 16 10 0x28be908a509a38b808382832302c481028082806) (qT 16 10 0x28be908a509a38b808382832302c481028082806)) (qS 95 (qS 101 (qS 67 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) (qT 19 23 0x1001e8a0430c0cb1817ca0268185c0206a0216818188102c0204e1a0901c11808210583820064400c34015340200a0347e0484c0105000)) (qS 31 (qT 13 4 0x41f422901c80a) (qT 19 25 0x2b03e1410c1832c0c5f8509ac40e8e02e00835008b4060c4041600827068480708c021080419390303105cd00a8d0101881e0d0340e0483c0202800)))) (qS 61 (qT 22 26 0xd601e9940860102fc0308e1f81d0448b80041a8008b4324190648600c8168018520c81400684800e118008420cc1003503411c0c01f82e0d00a81a02007e0787181a02c01001800) (qS 64 zbY (qT 22 23 0x2a008004832c650be5682681208e0702e01206a0242d009062024148750480fc118090420481002c8381dc0c8900309600a9d402012c0691b81215600834000)))) (qS 61 (qT 22 26 0xd601e8c60ca0102fc0308a1f81d18e08c1122e00106a0022d0630600c81683205001a12003846002108330400d40d04703007e0b83402a0680801f81e1c60680180e02c01001800) xVZ)) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) xVZ) (qS 31 (qT 13 4 0x41f422901c80a) (qT 20 25 0x4703e0f09a9c0745c0b80206a010b402066010620085a008500d048070460104202840010325e0302702e6802a00828340202701e0d01a0c0120a00407800))))))))
private noncomputable def qtD:ugQ.Proof:=(qT 21 26 0x10134008442241e5201e8020bc0208c0304c1f81d00612c1b8b9008350022d0060a40104e0342400e11816070020320fc170d00a8340401f81e17c0d006038050100b004)
private noncomputable def jrY:ugQ.Proof:=(qS 70 (qS 47 (qS 55 (qT 14 4 0x81b90662188856) (qS 61 (qS 30 (qT 23 25 0x16303ce500f40281b80782f2760740ea12c2962e4028350028b400a0b0014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 23 25 0x4283c8f00f40101b80302f0fc07419212c19a2e4010350010b40040b00081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e1380341920380b002045800)) (qS 64 zbY (qT 21 22 0x3001000c06e0902f07c2e4680740606a0185a0181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 22 22 0x2c81781408c0281a8050b40501980a062104120230460141080a0400160e01e0341400c10802c8200a8280284100804101a2760483b00c0be0092f000) (qS 61 (qS 30 (qT 23 26 0xb181e72807a00a0bc0c82313b03a07509614b1720141a80145a01e06601e0c4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 23 26 0x2141e47807a0040bc0502307e03a0c90960cd1720081a80085a00c06600c0c40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e1380341920380b002045800)) (qS 64 zbY (qT 21 23 0x6002000c0bc3c08c0f85c8d00e80c0d4030b4120330481880c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))))))) (qS 101 (qS 67 (qS 71 (qT 14 7 0x108e82190cb4258862215080e) (qS 69 (qS 47 (qT 14 4 0x217a08c4190860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 61 (qS 30 (qT 23 26 0xb181e72807a00a0bc078238050462760740ae12c2962e4028350028b401e0a4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800) (qT 23 26 0x2141e47807a0040bc030238020460fc07417a12c19a2e4010350010b400c0a40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e13803417a0380b002045800)) (qT 17 10 0x300f4908a141d020e05064301824080e03050102806))))))) (qS 61 (qS 30 (qT 23 26 0xb181e72807a0ea1140c82180f065a7607414b1720141a80145a00f06200a0b0014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 22 26 0xcc0f35807a33c2280a08601832c7e0740862e40106a0022d0030620041600104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686780e02c01034800)) (qS 64 zbY (qT 21 23 0x6002007810c240cb0f85c8d00e80c0d4030b4090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000))))) (qT 13 3 0x4219108864)) (qS 69 (qS 47 (qT 14 4 0x21790ca8230860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 61 (qS 30 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x8448b9) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 12 2 0x84483a) (qS 34 (qT 12 2 0x844800) (qS 34 (qS 77 (qT 22 26 0x1982683484411c0f35807a0041780208c0182607e074324258688b90041a8008b400c1480104e01a120038460021083503407e0b83402a0dc0a01a02007e0787181a1920380b004) (qT 21 26 0x101344483ca403d00417804118060983f03a00c258371720106a0045a00c1480209c0684801c2300210816070020320fc170d00a8340401f81e17c0d006038050100b004)) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483c) (qS 38 (qT 12 2 0x84c800) (qS 38 (qS 77 (qT 22 26 0x1982683484c0021104703cd601e80105e008230060981f81d0c90961a22e40106a0022d0030520041380684800e1183503407e0b83402a0dc0a01a02007e0787181a1920380b004) qtD) (qS 38 (qT 12 2 0x84c806) (qS 38 (qT 12 2 0x84c83c) (qS 38 (qS 77 (qT 16 12 0x109a084c807a2074209610b90834082e0828081e101a100e) qtD) (qS 38 (qT 22 24 0x2761300284458c0f33807a0141780a08c0782601809611c2e40506a00a2d00f05201413820848046118138380280d10402a0500a08202021e0680c00e0dc010a5000) (qS 38 (qT 13 4 0x426425917280e) (qS 38 (qT 13 4 0x426422902080c) (qS 38 (qT 12 2 0x84c8b9) (qS 38 (qT 12 2 0x84c80c) (qS 38 (qT 19 26 0x1ac26008448e07804178104606098fc0e978259985c8283a020d4022d018290104e0d0900e11804191f82e68054100a0d0101f81e0d034bc038580234800) (qS 38 (qS 77 (qT 16 9 0x109a084c807a109608b908340828101a080e) qtD) (qS 38 (qT 12 2 0x84c82c) (qS 38 (qT 15 3 0x213203d081a) (qS 38 (qT 22 26 0xcc1300084411c0f35807a0041780208c0182607e074324258688b90041a8008b400c1480104e01a120038460d40d01f82e0d00a8040280680801f81e1c60686480e02c01034800) (qS 38 (qS 77 (qT 13 3 0x4269098828) (qT 21 25 0x1809a34c26006110c80796808a03046018262f40e80306a00c5a00c148270900a846018200d60e0d90645e82e4e015138080bd03c1381a5a00810c030e201021004)) (qT 23 26 0x104260028442c6079ca01e80282f00a08c03c1309d81d02b84b0a58b900a0d400a2d00782900504e02308c0cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800))))))))))))))))))))))))) (qT 23 26 0x2141e47807a0040bc0102300604c0fc07417a12c19a2e4010350010b400c0a40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e13803417a0380b002045800)) (qT 17 10 0x300f4908a141d020e05064301824080e03050102806))))))) (qS 71 (qT 13 6 0x211d08a84221890a880e) (qS 61 (qS 93 (qS 30 (qT 23 25 0x16303c005175dc01e83904500a08c4ec0e82842e4028350028b40050a008212008c2300284200f0800c60e008c1a09d82e2080540500a04101009d81e21d0340e40381b802007800) (qT 22 26 0xcc0f35807a018238c908a0082307e0740862e40106a0022d00105800c1480104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686480e02c01034800)) (qS 30 (qT 23 26 0xb181e0050bbe500f40782382b84500a08c4ec0e82962e4028350028b401e0a4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800) (qT 22 26 0xcc0f0010bbd601e80608e3242280208c1f81d0218b90041a8008b400c1480104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686480e02c01034800))) (qS 64 zbY (qT 21 23 0x6002003c1081f0b91a01d0181a80616806066090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))))))
private noncomputable def jn3:ugQ.Proof:=(qS 92 (qS 70 (qS 57 (qT 21 26 0x3180e43208c1bc1d0141a8051681e066078310141600a09c2084808c2300a1085b0645602c820150500a18c04c8202018c0e0820686302c67812028050ec0186100407000) (qS 59 (qS 58 (qT 21 26 0x2900e904072190460de0e80a0d4028b40f03303c1880a0b00504e10424046118050842d8322b0164100a8280508202218c0e0820686302c67812028050ec0186100407000) (qT 19 25 0x7e0746b0ec28232305c0283a64124041a8045a06066060c4041600827068480708c021080419470303f05cd00a820141a0203f03c1a068580234800)) (qS 62 (qS 58 (qT 19 26 0x3203a15876680e428230141d0106a01168181981831010580209c1a1201c230084201064d00a820141a022250381a068940b19012020142e02144030e002) (qS 61 (qS 63 (qT 18 8 0xa1fb007a081f04876020e0203418068100a) (qT 22 25 0x7a87ed601e87e0740cc1f00a08c19e2480106a0022d00606600c188010580041380684800e118008420d40d00103007e0b83402a0100a01a02007e0787181a1180200b004)) (qS 64 zbY (qT 21 23 0x600200781183403a0303500c2d0480cc120620302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)))) (qS 68 (qT 15 8 0x9110a1f041c2832605840294042806) (qS 69 (qT 13 4 0x8452221170810) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) (qS 64 zbY (qT 20 23 0x800801407c1408c030b80206a010b40c06606062020580204e0d04807046010420583810032100302802a08028340200501a1f8120980205000))) (qS 31 (qT 13 4 0x41f422901c80a) (qT 18 26 0x640f8287c241db40722823140b8041a808b418198306204160104e1a1203846021080832540c0682ed00a8402868088681e1a068c812060081000))))))))) (qS 58 (qS 66 (qS 57 (qT 21 26 0x3180e4190841bc1d0141a80516805066078310141600a09c2084808c2300a1085b0645602c820150500a18c04c8202018c0e0820686302c67812028050ec0186100407000) (qS 68 (qT 15 11 0xa22203a183a3064c0b080e101610246021c030802) (qS 69 (qT 13 4 0x8452221170810) (qT 20 27 0x5608a9c0720f084800740783a0306a018b40306609062030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e2e00a01006148021e000)))) (qS 57 (qT 21 26 0x2b80e4050841b01d0141a805168050660142d00a14041090118460142101e100490644402c820150500a15c04c8202015c0e0820685702c64812028050bc0185b00408800) (qT 20 26 0x9c07247084800741d03a0306a018b403066220601285a12850138480a8460184215840018329c02a0c0284e0220c81c1381a0c816358120300a010061480208800))) FA2)) (qS 75 (qT 13 4 0x84b224902080c) (qS 66 (qS 58 (qS 57 (qT 21 26 0x3180e4190840285c8de0e80a0d4028b40283303c1880a0b00504e10424046118050842d8322b0164100a828050c6026410100c6070410343181633c090ec0186100407000) (qS 63 (qS 76 (qT 14 7 0x209821f883a431085a2140840) (qS 47 (qT 20 27 0x785e9c07280074560962e0b90783a0306a018b40306601862030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e01006148021e000) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 20 24 0x3685e16074030840306a018b40306603062138480a846018420304009034030305802c9c02a0c0284e0200581c1381a05816320120a0081100266000) (qS 70 (qT 20 27 0x1e08c0305e9c07280074560962e0b90783a0306a018b412066090620304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e01006148021e000) (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x8448b9) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 12 2 0x84483a) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 21 26 0x5e0880a08c0282f078262080e5300740a05c8ba0e80a0d4028b4078290141384109011846014210920c8880590402a0a014208088570382081a15c0b1920485b00410000) (qT 20 27 0x18440608c0305e120989c07280074440962e0b90783a0306a018b4090520304e138480a846018329c02a0c0284e0220c81c1381a0c816358122200e01006148021e000)))))))))))))))) (qT 20 26 0x1b07e9c07280074030844a096280b90a83a0306a018b40306603062138480a8460184203040018329c02a0c0284e0220c81c1381a0c816358122500e0100614802))) (qS 76 (qT 13 6 0x213108484b21890a880e) jrY)) (qS 67 (qT 13 3 0x4219108866) (qS 61 (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qT 20 24 0x45098c807a0408657084148b90206a010b42b8600585a22852058500d0480704601042078400b834100306802a08028340202601a1f8120980219000)) (qS 64 zbY (qS 78 (qT 23 23 0x960273a80400530b91330740481a80485a0120660120c40121680242807504807e08c0241080b42002083804806c17c0c8240141d402009603446e0482ac01047800) (qS 88 (qS 79 (qT 22 26 0x630278320b0ac0270050b90de0e80506a00a2d01e06603c1880505801413820848046118028420b60c90402a0500a0c60262080803181c0d60603181619e0483b0060c200807000) (qS 84 (qT 21 27 0x1502a27013c3c0b00385c8e80e80c0d4030b4120330481880c0b00604e1382405411806084158380fc1b0b80c84e05d3802a0c0142700884e03c2701a258090a80401200411000) (qS 85 (qT 23 24 0x8001544e02a0320580ad0b90140d40142d01e03301e0620140b00281382082402304600a08400e0e00a01b0140348100540a00a08201008101a13b02427003817c0107d000) (qT 21 23 0x6002a8781601f0b91a01d0181a80616824066090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))) (qS 83 (qS 93 (qS 76 (qT 14 8 0x82608ba20e90c421408402020806) (qT 23 23 0x9c82601285d1710a660c1613e0270a805c98306a0121684e41481282807504807e08c024108d402000283822c064ea00a8240141d402005403046e04848004055802)) (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qT 22 23 0x23209804c2ece10a67982c37809c4e02e4f306a0242d11905204c138750480fc11809042380100068380900d8be032ea00a8480287500800601a46e04855802))) (qS 79 (qT 22 21 0x16c09e01429a2809c0142e43683a00a2d0208480461180284208a0c90402a0500a0b60262080802d81c0920602d816196048330060ba0080d000) (qS 84 (qT 19 22 0x150546809e0414c5c0e8085a0d0480e08c041083c1c0a8361e064340bb4015080286804434078680d190122a02010030180104000) (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qS 81 (qS 71 (qT 13 6 0x211d0a285421890a880e) (qS 85 (qT 23 24 0x8001540f02387e0540140b015a1720281a80285a00a05803c0a40281382082402304600a08400e0e00a01b0140348100540a00a08201008101a13b0241f803817c0107d000) (qT 21 23 0x6002a8481440c0b00f85c8d00e80c0d4030b4090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000))) (qS 47 (qT 13 3 0x217a144860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 20 24 0x3a85eaa0a2a809e040a61a0c0020b4550602a85a2a8501a0480e046020422a8403a834040301502e1002854022140201501e348124600808802b6800) (qS 85 (qT 22 26 0xb402a83a0a208c2a06809e008298138b90042d01d06003a1680e850034120070460041080e84002a0d8168340340b9d002a0200a0340220340783a01a0640481180e00c0081b000) (qT 22 24 0xa802a81205e168260800b920c0e81206a0242d0120660241882d052048138750480fc118090420820e02403617c0ca5802a1200a1d402012c0691b8121560085e000))))))))))))))))))))
private noncomputable def qh6:ugQ.Proof:=(qS 53 (qS 73 (qS 56 (qT 13 3 0x41c1050814) (qS 58 (qT 15 11 0x101d144918326058407080b181410246021c030802) (qS 75 (qS 70 (qT 20 26 0xa08c020967e074080703c8920106a008b40606603062010580104e06848038460084237036020321f82e0302c3402a1a0201f81e0681a0101002808978060b004) (qT 20 24 0x208c020967e074080703b0920106a008b40085a008500684803846008420184035836008321f82e3402a1a0201f81e0681a0101002808918060b004)) (qT 13 4 0x84b224901c80a)))) (qS 29 (qS 56 (qT 13 3 0x41c1050814) FRg) jn3)) (qS 73 (qS 56 (qT 13 3 0x41c1050814) (qS 58 (qT 15 11 0x101d144918326058407080b181410246021c030802) (qT 20 19 0x7e074080703d8920106a008b406848038460084237036010321f82e0202c3402a1a0201f81e0681a02808978060b004))) (qS 56 (qT 13 3 0x41c1050814) (qS 69 (qS 63 (qS 57 xhB (qS 75 (qT 13 4 0x84b224902080c) (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 18 19 0xd888b01d34072181c0106a022d068480e1180842d00a8102868088481c1a06848164804810061c0089800)) (qS 61 (qS 30 (qS 59 (qT 19 18 0x1b03b4703cfc0e8181c18c490106a011681a1201c23008423f05cd00a808141a0203f03c1a068580234800) (qT 23 21 0xa087611c079bc01e87e03a09d87e1a41140081a80085a00d04800e08c0041081a41c00603407e05c1a00a80401403402007e03c3ac06834808016004)) (qT 22 21 0x3303cd801e87e074238258208920041a8008b401a120038460021083603411c0c01f82e0d00a8040280680801f81e1ca0684700e02c01034800)) qDE)))) (qS 57 (qT 21 20 0xc603901c1f8500e00506a0145a0821202308c02842144191440b208054c6026410100c6070410343181611c0a19e0487600c30802) (qS 72 (qS 58 (qT 18 19 0x2c074042434072261f8807036248106a022d068480e1180842d00a9a02212070681a120592012040187002) (qS 61 (qT 22 19 0x36007a1f81d0370901ee1f80807019e2480106a0022d00684800e118008420d80d01f82e0d00a81a02007e0787281a11c0200b004) zUl)) (qS 68 (qS 58 (qT 15 11 0x101d144418903064c0b080e101610246021c030802) (qS 61 (qS 62 (qT 22 19 0x3307cd801e87e0741ee1f8678920041a8008b401a120038460021083603407e0b83402a0100a01a02007e0787281a11c0200b004) (qT 15 8 0x50f9222041c2832605840294042806)) (qT 16 8 0x807a1888089008360832101808082806))) (qS 58 (qT 18 19 0x2c074362203090d01c8987e041a808b41a12038460210b402a100a1a02212070681a120592012040187002) (qS 61 (qT 23 21 0x75007a4ec0e8282220b543f0cc08a00a0d400a2d0104240118460050840cc0e00781a09d82e2080540500a04101009d81e215034198040b1804037004) (qT 17 10 0x300f428904845020e05064301824080e03050102806))))))) (qS 57 (qT 20 22 0x7c0724708a180700306a018b4138480a84601842030320602c9c02a3e0264e0200f81c1381a0f816370122380e2380a070061600219800) (qS 61 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qT 21 22 0x5d07cf007a4a0392682280a0d4028b410424046118050840f0342681804a0ba0805414028250110e00802503c3e81a22c091340381d0043e800)))) (qS 64 zbY (qS 79 (qT 22 19 0xa809ed00200400700201a8040b40d01201c046010108308360680c8540263400801501c05405812014222048ac0060c200832000) (qT 20 21 0x4809e200700406a020b41a0480e046020420203822836040320902ed002a24022440200901e1a01a3a8120400a580060e80222000)))))))))
private theorem zXj {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)*e<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f10L:(-1)*a<=0) (f11L:(-1)*z<=0) (f12L:(8)*dq1+(-1)*g<=0) (f13L:(-8)*dq1+g<=0) (f14L:k+(-1)*r+(-4)*u+w+z<=0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f16L:(-1)+(-1)*D<=0) (f17L:(-1)*D+(2)*dq2+(-1)*u<=0) (f18L:(2)*dq2+(-1)*u<=0) (f19L:(-1)+(-2)*dq2+u<=0) (f21L:(-1)+a+(-2)*dq3<=0) (f23L:(-1)+dq1+(-2)*dq4<=0) (f24L:(8)+(-1)*g<=0) (f25L:z<=0) (f26L:(-1)*e+v<=0) (f27L:a+(2)*g+(-1)*r+(-1)*w<=0) (f28L:(-1)*a+(-2)*g+r+w<=0) (f29L:(-1)*i+(-2)*r+(4)*v+w<=0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0) (f31L:v<=0\/(1)+(-1)*a<=0) (f32L:v<=0\/(-1)+a<=0) (f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f36L:(-1)*M+(-1)*i<=0) (f37L:(-1)*cr<=0) (f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (f39L:(-1)*mark<=0) (f40L:(-1)*pure<=0) (f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0) (f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0) (f45L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f46L:M+a+(-2)*fer+(-1)*sy<=0) (f47L:(2)*dq6+e+(-1)*fer<=0) (f48L:(-2)*dq6+(-1)*e+fer<=0) (f49L:fer+(-1)*r<=0) (f50L:(-1)*sy<=0) (f51L:(-1)+sy<=0) (f52L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0) (f53L:(-1)*fer+r<=0\/g<=0\/(2)+(-1)*e<=0\/e<=0\/(-1)+(2)*g+i+(-1)*r<=0\/(1)+(-1)*sy<=0) (f54L:(2)*dq7+fer+(-1)*r<=0) (f55L:(-1)+(-2)*dq7+(-1)*fer+r<=0) (f56L:(-1)*dq7+(2)*dq8<=0) (f57L:(-1)+dq7+(-2)*dq8<=0) (f58L:(-1)+M+(-2)*dq9+(-1)*w<=0) (f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0) (f60L:(-1)*ch+(2)*dq9+w<=0) (f63L:(1)+dq8<=0\/(-1)*dq8<=0) (f65L:(1)+dq3<=0\/(-1)*dq3<=0) (f66L:dq2<=0\/(1)+(-1)*dq2<=0) (f67L:(-2)+u<=0\/(3)+(-1)*u<=0) (f68L:(-11)+w<=0\/(12)+(-1)*w<=0) (f72L:(-3)+dq6<=0\/(4)+(-1)*dq6<=0) (f73L:(-1)+dq1<=0\/(2)+(-1)*dq1<=0) (f74L:(-2)+a<=0\/(3)+(-1)*a<=0) (f75L:i<=0\/(1)+(-1)*i<=0) (f76L:dq4<=0\/(1)+(-1)*dq4<=0) (f78L:D<=0\/(1)+(-1)*D<=0) (f80L:(-3)+dq7<=0\/(4)+(-1)*dq7<=0) (f81L:(-1)+dq8<=0\/(2)+(-1)*dq8<=0) (f83L:(-6)+r<=0\/(7)+(-1)*r<=0) (f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f86L:dq8<=0\/(1)+(-1)*dq8<=0) (f88L:dq6<=0\/(1)+(-1)*dq6<=0) (f89L:a<=0\/(1)+(-1)*a<=0) (f90L:(-5)+r<=0\/(6)+(-1)*r<=0) (f91L:b<=0\/(1)+(-1)*b<=0) (f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0) (f93L:(1)+dq6<=0\/(-1)*dq6<=0) (f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0) (f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0) (f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0) (f97L:(-16)+r<=0\/(17)+(-1)*r<=0) (f98L:(-8)+dq7<=0\/(9)+(-1)*dq7<=0) (f99L:(-8)+u<=0\/(9)+(-1)*u<=0) (f100L:(-15)+ch<=0\/(16)+(-1)*ch<=0) (f101L:(-8)+dq0<=0\/(9)+(-1)*dq0<=0) (f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0) (f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0) (f104L:(-7)+dq7<=0\/(8)+(-1)*dq7<=0) (f105L:(-3)+dq8<=0\/(4)+(-1)*dq8<=0) (gecaseL:(1)+(-1)*g<=0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq4+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0) (vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0) (eBitsL:e<=0/\(-1)*e<=0\/(-1)+e<=0/\(1)+(-1)*e<=0) (syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq4HiL:(-15)+(-16)*dq4+g<=0) (dq6LoL:(2)*dq6+(-1)*fer<=0) (dq6HiL:(-1)+(-2)*dq6+fer<=0) (dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0) (dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0) (dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zZX qh6 ⟨⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨f3L,⟨f4L,f5L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,⟨f13L,f14L⟩⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f21L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,f26L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27L,⟨f28L,f29L⟩⟩,⟨f30L,⟨f31L,f32L⟩⟩⟩,⟨⟨f35L,⟨f36L,f37L⟩⟩,⟨⟨f38L,f39L⟩,⟨f40L,f42L⟩⟩⟩⟩,⟨⟨⟨f43L,⟨f45L,f46L⟩⟩,⟨f47L,⟨f48L,f49L⟩⟩⟩,⟨⟨f50L,⟨f51L,f52L⟩⟩,⟨⟨f53L,f54L⟩,⟨f55L,f56L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f57L,⟨f58L,f59L⟩⟩,⟨f60L,⟨f63L,f65L⟩⟩⟩,⟨⟨f66L,⟨f67L,f68L⟩⟩,⟨f72L,⟨f73L,f74L⟩⟩⟩⟩,⟨⟨⟨f75L,⟨f76L,f78L⟩⟩,⟨f80L,⟨f81L,f83L⟩⟩⟩,⟨⟨f84L,⟨f86L,f88L⟩⟩,⟨⟨f89L,f90L⟩,⟨f91L,f92L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f93L,⟨f94L,f95L⟩⟩,⟨f96L,⟨f97L,f98L⟩⟩⟩,⟨⟨f99L,⟨f100L,f101L⟩⟩,⟨⟨f102L,f103L⟩,⟨f104L,f105L⟩⟩⟩⟩,⟨⟨⟨gecaseL,⟨badL,vBitsL⟩⟩,⟨eBitsL,⟨syBitsL,dq2RemL⟩⟩⟩,⟨⟨dq3RemL,⟨dq4HiL,dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem zWj
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (puren:0<=pure)
 (outn:0<=out)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (pu1:i=0->v=0->k=7->r=7->e=1->w=12->g=8->a=3->1<=pure)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (sy1:fer<r->0<g->e=1->r<2*g+i-1->sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch):
 0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*D)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*cr+(7)*mark+(13)*pure+(2)*ch:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)*e<=0:=znz en
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:(-1)*r<=0:=wxQ rn
  have f10L:(-1)*i+(-1)*k<=0:=zyS ki
  have f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f12L:(-1)*a<=0:=wlr an
  have f14L:(8)*dq1+(-1)*z<=0:=by clear*-zd;omega
  have f15L:(-8)*dq1+z<=0:=by clear*-zd;omega
  have f16L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f18L:(-1)+(-1)*D<=0:=wpp lo
  have f19L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f21L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f22L:(-1)*a+(2)*dq3<=0:=by clear*-;omega
  have f23L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f26L:(-15)+(-16)*dq5+g<=0:=by clear*-;omega
  have f27L:(-1)*g<=0:=zxs g0
  have f28L:g<=0:=zvL g0
  have f29L:(-1)*i+(-1)*r+w<=0:=zvX wi
  have f32L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f33L:(-1)*cr<=0:=wlx crn
  have f34L:(-1)*mark<=0:=wlE markn
  have f35L:(-1)*pure<=0:=wls puren
  have f37L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f38L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f39L:(2)*dq7+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f40L:(-2)*dq7+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f42L:(-1)*sy<=0:=wu2 syLo
  have f43L:(-1)+sy<=0:=wvf syHi
  have f44L:(2)*dq8+fer+(-1)*r<=0:=by clear*-;omega
  have f45L:(-1)+(-2)*dq8+(-1)*fer+r<=0:=by clear*-;omega
  have f46L:(-1)*dq8+(2)*dq9<=0:=by clear*-;omega
  have f47L:(-1)+dq8+(-2)*dq9<=0:=by clear*-;omega
  have f48L:(-1)+M+(-2)*dq10+(-1)*w<=0:=by clear*-;omega
  have f49L:(-1)*ch+(2)*dq10+w<=0:=by clear*-contact2;omega
  have f52L:(1)+dq0<=0\/(-1)*dq0<=0:=by clear*-;omega
  have f54L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f57L:(1)+dq5<=0\/(-1)*dq5<=0:=by clear*-;omega
  have f61L:e<=0\/(1)+(-1)*e<=0:=by clear*-;omega
  have f62L:(-1)+k<=0\/(2)+(-1)*k<=0:=by clear*-;omega
  have f64L:dq9<=0\/(1)+(-1)*dq9<=0:=by clear*-;omega
  have f67L:(1)+dq10+(3)*i+(2)*k+(-2)*v<=0\/(-1)*dq10+(-3)*i+(-2)*k+(2)*v<=0:=by clear*-;omega
  have f70L:(2)+dq10<=0\/(-1)+(-1)*dq10<=0:=by clear*-;omega
  have f72L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f73L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f74L:(1)+dq7<=0\/(-1)*dq7<=0:=by clear*-;omega
  have f77L:k<=0\/(1)+(-1)*k<=0:=by clear*-;omega
  have f82L:(-3)+r<=0\/(4)+(-1)*r<=0:=by clear*-;omega
  have f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0:=by clear*-;omega
  have f86L:dq0<=0\/(1)+(-1)*dq0<=0:=by clear*-;omega
  have f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0:=by clear*-;omega
  have f95L:dq3<=0\/(1)+(-1)*dq3<=0:=by clear*-;omega
  have badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(-21)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0:=by
   clear*-bad g0
   omega -splitDisjunctions
  have bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0:=by
   clear*-ii bi bn vn iv
   omega
  have rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0:=by
   clear*-vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq7LoL:(2)*dq7+(-1)*fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq7HiL:(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq8RemL:(2)*dq8+fer+(-1)*r<=0/\(-2)*dq8+(-1)*fer+r<=0\/(1)+(2)*dq8+fer+(-1)*r<=0/\(-1)+(-2)*dq8+(-1)*fer+r<=0:=by
   clear * -
   unfold dq8
   omega
  have dq9RemL:(-1)*dq8+(2)*dq9<=0/\dq8+(-2)*dq9<=0\/(1)+(-1)*dq8+(2)*dq9<=0/\(-1)+dq8+(-2)*dq9<=0:=by
   clear * -
   unfold dq9
   omega
  have dq10RemL:(-1)*M+(2)*dq10+w<=0/\M+(-2)*dq10+(-1)*w<=0\/(1)+(-1)*M+(2)*dq10+w<=0/\(-1)+M+(-2)*dq10+(-1)*w<=0:=by
   clear * -
   unfold dq10
   omega
  exact @qdM i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f21L f22L f23L f26L f27L f28L f29L f32L f33L f34L f35L f37L f38L f39L f40L f42L f43L f44L f45L f46L f47L f48L f49L f52L f54L f57L f61L f62L f64L f67L f70L f72L f73L f74L f77L f82L f84L f86L f92L f95L badL bBitsL rBitsL dq2RemL dq3RemL dq7LoL dq7HiL dq7RemL dq8RemL dq9RemL dq10RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have cPaid:cr>=(if 0<g/\e=1/\0<a/\i=0/\v=0 then 1 else 0):=by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon:0<=e:=en
  have f23:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear*-sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase:0<g:=by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)+e<=0:=wnu eu
  have f6L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f7L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f9L:(-1)*a<=0:=wlr an
  have f10L:(-1)*z<=0:=wpn zn
  have f11L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f12L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f14L:(-1)+(-1)*D<=0:=wpp lo
  have f15L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f16L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f17L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f18L:(4)*dq4+(-1)*u<=0:=by clear*-;omega
  have f19L:(-3)+(-4)*dq4+u<=0:=by clear*-;omega
  have f20L:(-1)+dq1+(-2)*dq5<=0:=by clear*-gd;omega
  have f21L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f22L:z<=0:=wxx zz
  have f23L:(-1)*e+v<=0:=by
   clear*-f23
   omega -splitDisjunctions
  have f24L:g+(-1)*r<=0:=by clear*-far;omega
  have f25L:(-1)*i+(-2)*r+w<=0:=by clear*-far;omega
  have f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f27L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f28L:(-1)*cr<=0:=wlx crn
  have f29L:(-1)*mark<=0:=wlE markn
  have f30L:(-1)*pure<=0:=wls puren
  have f32L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f33L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f34L:(-1)*fer+(-1)*i<=0:=zg2 ferLo
  have f35L:(2)*dq6+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f36L:(-2)*dq6+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f37L:(-1)*sy<=0:=wu2 syLo
  have f38L:(-1)+sy<=0:=wvf syHi
  have f39L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0:=by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f40L:(2)*dq7+fer+(-1)*r<=0:=by clear*-;omega
  have f41L:(-1)+(-2)*dq7+(-1)*fer+r<=0:=by clear*-;omega
  have f42L:(-1)+dq7+(-2)*dq8<=0:=by clear*-;omega
  have f43L:(-1)+M+(-2)*dq9+(-1)*w<=0:=by clear*-;omega
  have f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0:=by clear*-contact1;omega
  have f45L:(-1)*ch+(2)*dq9+w<=0:=by clear*-contact2;omega
  have f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f50L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f51L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f53L:(-1)+u<=0\/(2)+(-1)*u<=0:=by clear*-;omega
  have f54L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f55L:(1)+dq6<=0\/(-1)*dq6<=0:=by clear*-;omega
  have f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0:=by clear*-;omega
  have f58L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f60L:(-2)+(-1)*dq4+u<=0\/(3)+dq4+(-1)*u<=0:=by clear*-;omega
  have f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer<=0\/(2)+dq6+(-1)*dq8+e+(-1)*fer<=0:=by clear*-;omega
  have f63L:(-12)+w<=0\/(13)+(-1)*w<=0:=by clear*-;omega
  have f64L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f65L:dq5<=0\/(1)+(-1)*dq5<=0:=by clear*-;omega
  have f70L:dq6<=0\/(1)+(-1)*dq6<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have enonL:(-1)*e<=0:=by
   clear*-enon
   omega -splitDisjunctions
  have cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   clear*-cPaid
   split at cPaid<;>omega
  have badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0:=by
   clear*-ii bi bn vn iv
   omega
  have bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0:=by
   clear*-ii bi bn vn iv
   omega
  have syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0:=by
   clear*-syLo syHi
   omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3LoL:(-1)*a+(2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq6LoL:(2)*dq6+(-1)*fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6HiL:(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0:=by
   clear * -
   unfold dq7
   omega
  have dq8LoL:(-1)*dq7+(2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  have dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  exact @zXA i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f30L f32L f33L f34L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f49L f50L f51L f53L f54L f55L f57L f58L f60L f62L f63L f64L f65L f70L gecaseL enonL cPaidL badL iBitsL bBitsL syBitsL dq2RemL dq3LoL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8LoL dq8RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:(-1)*v<=0:=wn9 vn
  have f3L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)*r<=0:=wxQ rn
  have f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f7L:(-1)*a<=0:=wlr an
  have f8L:(-1)*z<=0:=wpn zn
  have f9L:(8)*dq0+(-1)*g<=0:=by clear*-gd;omega
  have f10L:(-8)*dq0+g<=0:=by clear*-gd;omega
  have f11L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f12L:(-1)+a+(-2)*dq1<=0:=by clear*-;omega
  have f13L:(-1)+(-2)*dq2+n<=0:=by clear*-;omega
  have f14L:(-1)+dq0+(-2)*dq3<=0:=by clear*-gd;omega
  have f15L:(1)+(-1)*dq0<=0:=by clear*-ge gd;omega
  have f16L:u<=0:=by clear*-near;omega
  have f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0:=by clear*-near;omega
  have f18L:(-1)*D+(2)*dq2<=0:=by clear*-near;omega
  have f19L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f20L:(-1)*cr<=0:=wlx crn
  have f21L:(-1)*mark<=0:=wlE markn
  have f22L:(-1)*pure<=0:=wls puren
  have f24L:(-1)*fer+(-1)*i<=0:=zg2 ferLo
  have f26L:(-2)*dq4+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f27L:fer+(-1)*r<=0:=zgm ferHi
  have f28L:(-1)+M+(-2)*dq5+(-1)*w<=0:=by clear*-;omega
  have f29L:(-1)*ch+(2)*dq5+w<=0:=by clear*-contact2;omega
  have f31L:(1)+dq1<=0\/(-1)*dq1<=0:=by clear*-;omega
  have f33L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f35L:(1)+dq5<=0\/(-1)*dq5<=0:=by clear*-;omega
  have badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq1+(208)*dq3+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0:=by
   clear*-ii bi bn vn iv
   omega
  have dq4LoL:(2)*dq4+(-1)*fer<=0:=by
   clear * -
   unfold dq4
   omega
  exact @qbP i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f3L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f24L f26L f27L f28L f29L f31L f33L f35L badL vBitsL dq4LoL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have f26:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear*-cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear*-ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43:(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/(0<=6+(-k)\/(0<=(-8)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=(-e)\/(0<=(-2)+e\/(0<=11+(-w)\/(0<=(-13)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=2+(-a)\/(0<=(-4)+a\/0<=(-1)+pure)))))))))))))))):=by clear*-pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear*-sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-2)+e\/(0<=(-e)\/(0<=1+(-2)*g+(-i)+r\/0<=(-1)+sy))))):=by clear*-sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase:0<g:=by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)*e<=0:=znz en
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f10L:(-1)*a<=0:=wlr an
  have f11L:(-1)*z<=0:=wpn zn
  have f12L:(8)*dq1+(-1)*g<=0:=by clear*-gd;omega
  have f13L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f14L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f16L:(-1)+(-1)*D<=0:=wpp lo
  have f17L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f18L:(2)*dq2+(-1)*u<=0:=by clear*-;omega
  have f19L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f21L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f23L:(-1)+dq1+(-2)*dq4<=0:=by clear*-gd;omega
  have f24L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f25L:z<=0:=wxx zz
  have f26L:(-1)*e+v<=0:=by
   clear*-f26
   omega -splitDisjunctions
  have f27L:a+(2)*g+(-1)*r+(-1)*w<=0:=by clear*-high;omega
  have f28L:(-1)*a+(-2)*g+r+w<=0:=by clear*-high;omega
  have f29L:(-1)*i+(-2)*r+(4)*v+w<=0:=by clear*-high;omega
  have f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0:=by clear*-high;omega
  have f31L:v<=0\/(1)+(-1)*a<=0:=by clear*-high ii iv vn;omega
  have f32L:v<=0\/(-1)+a<=0:=by clear*-high ii iv vn;omega
  have f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f36L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f37L:(-1)*cr<=0:=wlx crn
  have f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side8;omega -splitDisjunctions)))))))))
  have f39L:(-1)*mark<=0:=wlE markn
  have f40L:(-1)*pure<=0:=wls puren
  have f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0:=by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side12;omega -splitDisjunctions)))))))))))))
  have f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0:=by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side12;omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side13;omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side14;omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side15;omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side16;omega -splitDisjunctions)))))))))))))))))
  have f45L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f46L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f47L:(2)*dq6+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f48L:(-2)*dq6+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f49L:fer+(-1)*r<=0:=zgm ferHi
  have f50L:(-1)*sy<=0:=wu2 syLo
  have f51L:(-1)+sy<=0:=wvf syHi
  have f52L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0:=by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f53L:(-1)*fer+r<=0\/g<=0\/(2)+(-1)*e<=0\/e<=0\/(-1)+(2)*g+i+(-1)*r<=0\/(1)+(-1)*sy<=0:=by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f54L:(2)*dq7+fer+(-1)*r<=0:=by clear*-;omega
  have f55L:(-1)+(-2)*dq7+(-1)*fer+r<=0:=by clear*-;omega
  have f56L:(-1)*dq7+(2)*dq8<=0:=by clear*-;omega
  have f57L:(-1)+dq7+(-2)*dq8<=0:=by clear*-;omega
  have f58L:(-1)+M+(-2)*dq9+(-1)*w<=0:=by clear*-;omega
  have f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0:=by clear*-contact1;omega
  have f60L:(-1)*ch+(2)*dq9+w<=0:=by clear*-contact2;omega
  have f63L:(1)+dq8<=0\/(-1)*dq8<=0:=by clear*-;omega
  have f65L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f66L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f67L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f68L:(-11)+w<=0\/(12)+(-1)*w<=0:=by clear*-;omega
  have f72L:(-3)+dq6<=0\/(4)+(-1)*dq6<=0:=by clear*-;omega
  have f73L:(-1)+dq1<=0\/(2)+(-1)*dq1<=0:=by clear*-;omega
  have f74L:(-2)+a<=0\/(3)+(-1)*a<=0:=by clear*-;omega
  have f75L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f76L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f78L:D<=0\/(1)+(-1)*D<=0:=by clear*-;omega
  have f80L:(-3)+dq7<=0\/(4)+(-1)*dq7<=0:=by clear*-;omega
  have f81L:(-1)+dq8<=0\/(2)+(-1)*dq8<=0:=by clear*-;omega
  have f83L:(-6)+r<=0\/(7)+(-1)*r<=0:=by clear*-;omega
  have f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f86L:dq8<=0\/(1)+(-1)*dq8<=0:=by clear*-;omega
  have f88L:dq6<=0\/(1)+(-1)*dq6<=0:=by clear*-;omega
  have f89L:a<=0\/(1)+(-1)*a<=0:=by clear*-;omega
  have f90L:(-5)+r<=0\/(6)+(-1)*r<=0:=by clear*-;omega
  have f91L:b<=0\/(1)+(-1)*b<=0:=by clear*-;omega
  have f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0:=by clear*-;omega
  have f93L:(1)+dq6<=0\/(-1)*dq6<=0:=by clear*-;omega
  have f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0:=by clear*-;omega
  have f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0:=by clear*-;omega
  have f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0:=by clear*-;omega
  have f97L:(-16)+r<=0\/(17)+(-1)*r<=0:=by clear*-;omega
  have f98L:(-8)+dq7<=0\/(9)+(-1)*dq7<=0:=by clear*-;omega
  have f99L:(-8)+u<=0\/(9)+(-1)*u<=0:=by clear*-;omega
  have f100L:(-15)+ch<=0\/(16)+(-1)*ch<=0:=by clear*-;omega
  have f101L:(-8)+dq0<=0\/(9)+(-1)*dq0<=0:=by clear*-;omega
  have f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0:=by clear*-;omega
  have f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0:=by clear*-;omega
  have f104L:(-7)+dq7<=0\/(8)+(-1)*dq7<=0:=by clear*-;omega
  have f105L:(-3)+dq8<=0\/(4)+(-1)*dq8<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq4+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0:=by
   clear*-ii bi bn vn iv
   omega
  have eBitsL:e<=0/\(-1)*e<=0\/(-1)+e<=0/\(1)+(-1)*e<=0:=by
   clear*-en eu
   omega
  have syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0:=by
   clear*-syLo syHi
   omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq4HiL:(-15)+(-16)*dq4+g<=0:=by
   clear * -
   unfold dq4
   omega
  have dq6LoL:(2)*dq6+(-1)*fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6HiL:(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0:=by
   clear * -
   unfold dq7
   omega
  have dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  exact @zXj i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f35L f36L f37L f38L f39L f40L f42L f43L f45L f46L f47L f48L f49L f50L f51L f52L f53L f54L f55L f56L f57L f58L f59L f60L f63L f65L f66L f67L f68L f72L f73L f74L f75L f76L f78L f80L f81L f83L f84L f86L f88L f89L f90L f91L f92L f93L f94L f95L f96L f97L f98L f99L f100L f101L f102L f103L f104L f105L gecaseL badL vBitsL eBitsL syBitsL dq2RemL dq3RemL dq4HiL dq6LoL dq6HiL dq6RemL dq7RemL dq8RemL
private noncomputable def qdu:Lean.RArray ugQ.Formula:=(qR 31 (qR 15 (qR 7 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 5 (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))) (qR 6 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))))) (qR 11 (qR 9 (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0)))) (qR 10 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))))) (qR 13 (qR 12 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qM (-1) (qV 8)) (qN 0)))) (qR 14 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))))))) (qR 23 (qR 19 (qR 17 (qR 16 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))) (qR 18 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))))) (qR 21 (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))) (qR 22 (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0))) (qF (qL (qM (-1) (qV 7)) (qN 0)))))) (qR 27 (qR 25 (qR 24 (qF (qL (qV 7) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0)))) (qR 26 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 29 (qR 28 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0)))))))) (qR 46 (qR 38 (qR 34 (qR 32 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qR 33 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))))) (qR 36 (qR 35 (qF (qL (qM (-1) (qV 15)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 15)) (qN 0)))) (qR 37 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 31))) (qV 6)) (qN 0)))))) (qR 42 (qR 40 (qR 39 (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 41 (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 3)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 3))) (qN 0)))))) (qR 44 (qR 43 (qF (qD (qL (qA (qN (2)) (qV 31)) (qN 0)) (qL (qA (qN (-1)) (qM (-1) (qV 31))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qR 45 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))))))) (qR 54 (qR 50 (qR 48 (qR 47 (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0))))) (qR 49 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0)))))) (qR 52 (qR 51 (qF (qD (qL (qV 24) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 24))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 31)) (qN 0)) (qL (qM (-1) (qV 31)) (qN 0))))) (qR 53 (qF (qD (qL (qA (qN (-2)) (qV 3)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 3))) (qN 0)))) (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 26))) (qM (-26) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0)))))) (qR 58 (qR 56 (qR 55 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0))))) (qR 57 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))))) (qR 60 (qR 59 (qF (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))) (qR 61 (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))))) (qF (qD (qB (qL (qA (qA (qM (-1) (qV 14)) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qV 14) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (-1) (qV 14))) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0)))))))))))
private noncomputable def zrY:ugQ.Proof:=(qT 16 3 0x8050082c082a)
private noncomputable def xQh:ugQ.Proof:=(qT 20 20 0x2505e02054e0050050730106a0104a0603a06038070360d0340c8300c02e30022050181e8161280e2c80c0a0080c80221000)
private noncomputable def xRU:ugQ.Proof:=(qS 51 (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qS 40 zrY (qT 19 22 0x38028238580a0cdf018828270086a010940c120181d030380706c1a0d018190602e7c04c600887c0f0f81a1202c7005068061e008))) (qS 40 zrY (qT 19 22 0x380280d05c280cdf018828270086a010942a120181d030380706c1a0d054190602e7c04c600887c0f0f81a2102c340303c0103800))) (qS 40 zrY (qS 55 (qT 19 21 0x2a06ee00a00419be0310504e010d402128181d030380706c1a0d030173e026300443e0787c0d060164402834030180208800) (qT 19 22 0x503770050580c41413804350084a010900c0e8181c038360d068020c830171602630044160782c0d1081606028340303c010a800))))
private noncomputable def VD1:ugQ.Proof:=(qS 57 (qS 49 (qS 40 zrY (qS 42 (qS 45 (qT 20 26 0x8005a17054e0050600620a04e400760106a0104a0c848200462003e0603a06038070360d0342c8322b0300c02e300240c0200c01c20018188161a00c2200806802) (qS 47 (qS 60 (qT 20 24 0x1a07917054e005060062050730106a0104a0c8481a0400603a06038070360d0340c8322b0300c02e300240c0200c01c0501818816220080680220000) (qS 56 (qT 20 24 0x300711405a23054e0050050730106a0104a12848050440a0400503c0603a06038070360d0340d8321f0300c02e300241e8161000c0a0080c80201000) (qT 20 27 0x62070008781105e0a05a0405470050f4062028730086a0084a0284802844048400283c0303a030380383606834368300602e180241e8201e81c08810420080900442000))) (qT 20 24 0x2305e0405ae0050050730106a0104a0104801044020400103c0603a06038070360d0340d8300c02e30022040181e8161180e2980c0a0080c80220000))) (qS 61 (qS 45 (qS 38 (qT 13 4 0x826204902080c) (qT 21 27 0x158133b00b41e87a1f82a380140c00c40a04e6d83b0041a80209476046088211d80f80c074060380381b0340d0af0640c02e1801203008018038760180c40b0ac0384401006802)) (qS 51 (qS 47 (qS 60 (qS 56 (qT 20 24 0x3007112079230661005a1287be0050050730106a0104a040441a0400403c0603a06038070360d0340e8321f0300c02e30024010181e8160a0080c802) (qT 20 23 0x320700d079010547005094062028730086a0084a0d0400303a030380383606834220300602e18024128201281c02818060162a0080300432800)) (qS 50 (qT 20 27 0x68064848785905e70066e405a3907be005060062390730106a0104a39044128423903c0603a06038070360d034578300c02e300240c0200c01c188162c8102200806802) (qS 56 (qT 20 24 0x3007102064230661005a1287be0050040730106a0104a04044080400403c0603a06038070360d0340e8321f0300c02e300241e8161200c0a0080c802) (qT 20 22 0x62070050640c05e0105470050f40620086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)))) xQh) (qS 47 (qS 56 (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 25 0x685c30098601c4102d0087be00a0021cc20270086a010940211008200083c060740c0e01c1b0683407060180b8c012128161801c200184c0104800) (qS 43 (qT 19 24 0x500ac46170c0388205a010f7c014004398404e010d402128042201040010780c0e8181c038360d0683e0c03017180240d02c3003014021a000) (qS 55 (qT 12 2 0x86e856) (qT 20 19 0x1286e3007102066e00500a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161a00c0a0080c80221000))))) (qT 20 22 0x620700c05e0106670050f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 20 0x2505e02066e0050050730106a0104a0603a06038070360d0340c8300c02e30022050181e8161280e2c80c0a0080c80221000)))) (qS 47 (qS 56 (qS 51 (qS 45 (qT 21 26 0x2dc0b41a0700c83d0cc150e00a064062028272dc1d8010d40084a2dc2316e0f8060740303801c1b01a0d0850640602e0c012032080190385b8180480b0700481a0181e008) (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qT 20 24 0x1c0581405a0806630071e0050050730106a0104a05048050440a0400503c0603a06038070360d034118300c02e300241e8160d8121000c0a0080c802)) (qS 43 (qT 19 24 0x400ac36170502d04066300e3c014014398086a010940a120142205040050780c0e8181c038360d0683e0c03017180241102c20030040216000) (qS 55 (qT 12 2 0x86e856) (qT 20 24 0xd86e1405a0806630071e0050050730106a0104a05048050440a0400503c0603a06038070360d034118300c02e300241e8161000c0a0080c8021c000))))) (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 20 0xf0b868130083318071e00a01413804350084a060740c0e01c1b0683405060180b8c012130161a01c28018500104000) (qS 43 (qT 19 19 0xa8158942e01066300e3c014028270086a010940c0e8181c038360d0683e0c03017180240c02c3403018021b000) (qS 55 (qT 12 2 0x86e856) (qT 20 20 0x1286e0206630071e0050050730106a0104a0603a06038070360d0340c8300c02e30024050181e8161a00c0a0080c80221000)))))) (qT 20 23 0x620700c05e0105470050f4062028730086a0084a0303a030380383606834340300602e180241e8201e81c02818060100700c420080900444800)) xQh)))) xRU) (qS 49 (qS 42 (qS 48 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 40 zrY (qT 20 27 0xe00501405a250603c054600620106a0104a1f048050440a0400503c0603a06038070360d0341a0323d8300c02e05028300240c0200c01c18816128102280c2200806802))) (qS 40 zrY (qS 47 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 50 (qS 60 (qT 20 23 0x1a079e005017054600620a04e0106a0104a0c8481a0400603a06038070360d0340c8322b0300c02e300240c0200c01c18816220080680220000) (qT 20 27 0x8487868064e405a5905ee005070054600620106a0104a3904839044128423903c0603a06038070360d034578300c02e39028300240c0200c01c188162c8102200806802)) (qS 56 (qT 20 21 0x300710a064e0050230600106a0104a010480603a06038070360d034010320d8300c02e300241e8161180e0880c0a0080c8021f000) (qT 20 23 0x62070050640d05e70050f40620086a0084a008480303a03038038360683400832348300602e180241e8201e81c068100680c420080900443800)))) (qT 20 20 0x2305ee00500a04e0106a0104a010480603a06038070360d034010320d8300c02e300221e8161180e2b80c0a0080c8021f000)))) (qS 51 (qS 48 (qS 50 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 44 (qT 14 13 0x1858816906481820664120844410083c20c903020a1010) (qS 38 (qT 13 4 0x826204902080c) (qS 40 zrY (qT 20 22 0xe00501904c3905802054600620a04e0106a0104a0603a06038070360d0341e8300c02e300240c0200c01c188160c80e0d80c2200806802))))) (qS 40 zrY (qS 55 (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qT 20 21 0x170582206ee00500a06402054600620106a0104a0603a06038070360d0341e8300c02e300240c0200c01c188160c8121a00c06802)) (qT 19 22 0xc42e4206ee00a014190603001054600c4021a804250303a060700e0d8341a1b8300c05c6009030100601c0c0204c03048021b000)) (qT 13 4 0x437418102080c)))) (qS 40 zrY (qS 47 (qS 56 (qT 20 20 0x30071e005025060020540a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161280e0780c0a0080c80221000) (qT 20 22 0x620700c05e7005001054f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 19 0x2505ee0050020540a04e0106a0104a0603a06038070360d0340c8300c02e300221e8161280e2c80c0a0080c80221000)))) (qS 40 zrY (qS 47 (qS 56 (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 20 0xf0b868130c038f0050020cc1413804350084a060740c0e01c1b0683405060180b8c012130161a01c28018500104000) (qS 43 (qT 19 19 0xa8158942e18071e00a00419828270086a010940c0e8181c038360d0683e0c03017180240c02c3403018021b000) (qS 55 (qT 12 2 0x86e856) (qT 20 19 0x1286e30071e0050020660a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161a00c0a0080c80221000))))) (qT 20 22 0x620700c05e7005001066f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 19 0x2505ee0050020660a04e0106a0104a0603a06038070360d0340c8300c02e300221e8161280e2c80c0a0080c80221000))))) xRU))
private noncomputable def qhL:ugQ.Proof:=(qS 39 (qT 13 3 0x4139050818) VD1)
private theorem zZy {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)*e<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:(-1)*r<=0) (f10L:(-1)*i+(-1)*k<=0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f12L:(-1)*a<=0) (f14L:(8)*dq1+(-1)*z<=0) (f15L:(-8)*dq1+z<=0) (f16L:k+(-1)*r+(-4)*u+w+z<=0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f18L:(-1)+(-1)*D<=0) (f19L:(-1)*D+(2)*dq2+(-1)*u<=0) (f21L:(-1)+(-2)*dq2+u<=0) (f23L:(-1)+a+(-2)*dq3<=0) (f26L:(-15)+(-16)*dq5+g<=0) (f27L:(-1)*g<=0) (f28L:g<=0) (f29L:(-1)*i+(-1)*r+w<=0) (f32L:(-1)*M+(-1)*i<=0) (f33L:(-1)*cr<=0) (f34L:(-1)*mark<=0) (f35L:(-1)*pure<=0) (f36L:(-1)*out<=0) (f37L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f38L:M+a+(-2)*fer+(-1)*sy<=0) (f39L:(2)*dq7+e+(-1)*fer<=0) (f40L:(-2)*dq7+(-1)*e+fer<=0) (f42L:(-1)*sy<=0) (f43L:(-1)+sy<=0) (f48L:(-1)+M+(-2)*dq10+(-1)*w<=0) (f49L:(-1)*ch+(2)*dq10+w<=0) (f52L:(1)+dq0<=0\/(-1)*dq0<=0) (f54L:(1)+dq3<=0\/(-1)*dq3<=0) (f57L:(1)+dq5<=0\/(-1)*dq5<=0) (f62L:(-1)+k<=0\/(2)+(-1)*k<=0) (f70L:(2)+dq10<=0\/(-1)+(-1)*dq10<=0) (f72L:v<=0\/(1)+(-1)*v<=0) (f73L:i<=0\/(1)+(-1)*i<=0) (f74L:(1)+dq7<=0\/(-1)*dq7<=0) (f77L:k<=0\/(1)+(-1)*k<=0) (f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0) (f86L:dq0<=0\/(1)+(-1)*dq0<=0) (f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0) (f95L:dq3<=0\/(1)+(-1)*dq3<=0) (f97L:(1)+dq10<=0\/(-1)*dq10<=0) (f99L:(-2)+k<=0\/(3)+(-1)*k<=0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-26)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0) (bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0) (rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq7LoL:(2)*dq7+(-1)*fer<=0) (dq7HiL:(-1)+(-2)*dq7+fer<=0) (dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0) (dq10RemL:(-1)*M+(2)*dq10+w<=0/\M+(-2)*dq10+(-1)*w<=0\/(1)+(-1)*M+(2)*dq10+w<=0/\(-1)+M+(-2)*dq10+(-1)*w<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) qdu qhL ⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨⟨f3L,f4L⟩,⟨f5L,f6L⟩⟩⟩,⟨⟨⟨f7L,f8L⟩,⟨f9L,f10L⟩⟩,⟨⟨f11L,f12L⟩,⟨f14L,f15L⟩⟩⟩⟩,⟨⟨⟨⟨f16L,f17L⟩,⟨f18L,f19L⟩⟩,⟨⟨f21L,f23L⟩,⟨f26L,f27L⟩⟩⟩,⟨⟨⟨f28L,f29L⟩,⟨f32L,f33L⟩⟩,⟨⟨f34L,f35L⟩,⟨f36L,f37L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f38L,⟨f39L,f40L⟩⟩,⟨⟨f42L,f43L⟩,⟨f48L,f49L⟩⟩⟩,⟨⟨⟨f52L,f54L⟩,⟨f57L,f62L⟩⟩,⟨⟨f70L,f72L⟩,⟨f73L,f74L⟩⟩⟩⟩,⟨⟨⟨⟨f77L,f84L⟩,⟨f86L,f92L⟩⟩,⟨⟨f95L,f97L⟩,⟨f99L,badL⟩⟩⟩,⟨⟨⟨bBitsL,rBitsL⟩,⟨dq2RemL,dq3RemL⟩⟩,⟨⟨dq7LoL,dq7HiL⟩,⟨dq7RemL,dq10RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zVU:Lean.RArray ugQ.Formula:=(qR 37 (qR 18 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 13 (qR 11 (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))) (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 15 (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0)))) (qR 16 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))))) (qR 27 (qR 22 (qR 20 (qR 19 (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0)))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0))))) (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))))))) (qR 32 (qR 29 (qR 28 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qR 31 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qM (-1) (qV 20)) (qN 0)))))) (qR 34 (qR 33 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0)))) (qR 35 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 36 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 55 (qR 46 (qR 41 (qR 39 (qR 38 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0))))))))) (qR 40 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 43 (qR 42 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0)))) (qR 44 (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))) (qR 45 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))))))) (qR 50 (qR 48 (qR 47 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 49 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))))) (qR 52 (qR 51 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0))))) (qR 53 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qR 54 (qF (qD (qL (qA (qN (-9)) (qV 3)) (qN 0)) (qL (qA (qN (10)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qM (-1) (qV 25))) (qV 10)) (qN 0)) (qL (qA (qA (qN (3)) (qV 25)) (qM (-1) (qV 10))) (qN 0))))))))) (qR 64 (qR 59 (qR 57 (qR 56 (qF (qD (qL (qA (qA (qA (qA (qN (-1)) (qM (-1) (qV 27))) (qV 29)) (qM (-1) (qV 5))) (qV 13)) (qN 0)) (qL (qA (qA (qA (qA (qN (2)) (qV 27)) (qM (-1) (qV 29))) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))) (qR 58 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0)))))) (qR 61 (qR 60 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))) (qR 62 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qR 63 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 26))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))))) (qR 69 (qR 66 (qR 65 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))) (qR 67 (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))) (qR 68 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)))))) (qR 71 (qR 70 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 72 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 73 (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def qi7:ugQ.Proof:=(qS 43 (qS 47 (qT 13 3 0x4179044812) (qS 55 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 50 (qS 57 (qS 54 (qT 21 29 0x6406c32039414191160b41e05e0182b124228060f80305200c281081287308c420420901f0480f02a074270382281b00c0aaa00509001c0c80c0a8058320283f012340081160302800c32002) (qS 58 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807440280816) (qS 26 (qT 12 3 0x83483082a) (qT 23 28 0x1a10689801b25f83201e05e0060ac97e2280183e0030520030a04c21289842101203e0240780540e81381c1338360e405800c0a8a80140980261200381c80681500b12d81204502003002881004013804)))) (qT 21 27 0x7001d1400e40e05a0882f008158040f80205200828002128010840c03e0601e0380e83407002836050190680c05004c018223000e0280601402842010038060040283c0042b800))) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 24 0xe00741a06e0a05e010560107c0e052070500384a0d044038420603e0603c0703a0d038048360c8320d0303001c028121e8101100a0a0080c8021c800)) (qS 26 (qT 12 3 0x83483082a) (qT 21 28 0x1a01a7a01ca080c81706e0282f002158ed1140087c0602901814088094440420181f00c0f007074068382241b07a0b001054380283d0120600703d0340701621c090640288401009004))))) (qT 14 7 0x1064416a06e4148850611080c))) (qS 54 (qS 46 (qS 49 (qS 71 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 73 (qS 38 (qT 21 28 0x3c2600c24c300b40188f64031048178060ac0307c0182400c1002407c1203c0a81d09c0e0820604402aa8014018088c80409001c0c80c0a80583202868010060060500186400445000) (qS 38 (qT 12 2 0x84c82a) (qS 38 (qT 20 29 0x2084c3e05a640620f06e0905e01856060900187c0304e0184807846018400903e0903c0a83a138380182aa802803022320204801c0c818150160c814340101f00c0a0061900222800) (qS 38 (qT 12 2 0x84c878) (qS 38 (qT 22 27 0x8b04c01824c0308f6401883305e0181580607c006128018420900f82403c0a80e84e03801e0d91c02aa800a0048223200812001c0c8060540160c8050d00100600282800619000882800) (qT 22 28 0x6130060930c01680308f6401883305e0181580607c0061082403e0900f02a03a1380e0078361cc0c07902aa800a0048223200812001c0c8060540160c8050d00100600302800619000882800)))))) (qT 20 28 0x6092640620f06e0905e018560187c018780304e0184807846018400903e0903c0a83a138381f0302082aa802803022320204801c0c818150160c814340100a0061900222800))) (qT 20 28 0x308e640620f06e0905e01856060900187c018780184807846018400903e0903c0a83a138381f0302082aa802803022320204801c0c818150160c814340100a0061900222800)) (qT 22 28 0x900189e805c0c01b82705e018158120900181f00904e012120180460121002403e0900f02a03a1380e0018361fc0c08502aa800a00a82248007832018150058320143400402800619000888800)) (qT 14 3 0x185c81b0824)) (qS 51 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 22 0xe00740e0660206e0805e010560108a0107c0603e0603c0703a0d038010360c8320d0300a02e010223001c1e8100700e1300a0c80216000)) (qS 26 (qT 12 3 0x83483082a) (qS 52 (qT 21 26 0x18c0d09c034120337a01b0060dc0c05e00c2b006228030f80903e0481e02a0e827070018362dc160060a9500507a02600c11120070b703415016090070540283600806000) (qS 57 (qS 56 (qS 45 (qT 13 5 0x105a41820a901c80a) (qT 21 29 0x10e05a4e0387a01b01e0dc0905e00c2b0182400f1140187c01827006120030800903e0481e02a0e8270709002e2dc160060a9500507a02601811120070b703415016438060d802036008d9800)) (qT 17 12 0xc38401c870d020662013040602028081008070402830100802)) (qT 19 26 0x3d03934034180cde81b008370405e010ac02228043e0303e060780e0e8341c008363d058020a9c01400822300387a068380b0600e0e01508020480244000)))))) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 24 0xf00741105e020560207c02052010500084a008420c03e0c03c0e03a1a03802836190320d03068028018226001c0d0163d0100800a14008190023f800)) (qS 26 (qT 13 4 0x41a41990f080c) (qS 52 (qT 21 25 0x7e0683301a4a01b0060dc0c05e00c2b006228030f80903e0481e02a0e827070018361bc160060a9500504a02600c111200706f034150160900800c0281200818000) (qS 50 (qT 14 8 0x8190868422884a21088362048808) (qS 53 (qT 18 25 0xc86a0819240687c198106e0c1780856021f008480211008400c0f8303c0e0e868383c0b8082ae00a0102260070701656040f80c04020c802) (qT 19 24 0x250d4081907c1a0106e060bc02158043e008480108802100181f0303c070741a0e00415380280204460070380b0601001014a8020180245000))))))))))) (qS 47 (qT 13 3 0x4179044812) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 19 0x800740805e010560107c0603e0603c0703a0d0380d832060300a02e30028010223001c060161e8100f00a0c80216000)) (qS 26 (qT 12 3 0x83483082a) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 48 (qT 18 22 0x48180505a101780856021f0303e0c0f0383a1a0e098302a0ab802802089801c1206070161205118100a030400622008b000) (qS 49 (qT 13 3 0x41890c0820) (qS 57 (qS 54 (qT 18 24 0xa81b2a072c0188505a101780856021f0303e0c0f0383a1a0e098302a0ab802802089801e1206070161205118100a030400622008b000) (qS 56 (qT 21 23 0x2761c3d00d91a05a0602f006158030f80903e0481e02a0e8270708582e2dc1600c0a9500507a02600c11120070b7034150164680610202036008e4000) (qS 51 (qS 52 (qT 21 23 0x3181a0420cde806c4ec1a030178030ac0187c0481f0240f015074138382dc1600c0a9500507a02600c11120070b703415016084070600283600806000) (qT 17 12 0x1c340819830e100722013040602028081008070402830100802)) (qS 52 (qT 19 22 0x160346806c4806810178042b0087c0607c0c0f01c1d0683827058040a9c0141a02601044600709c0d070160b0200a0281c0207800) (qT 19 23 0x361a0c03348072080bc02158043e0303e060780e0e8341c0982e02054e00a09013008223003812060380b04814230203003044010b000))))) (qT 21 22 0x2700e4240340202f002158010f80303e0181e00e0e80d0701382c008150e00a09c048008220c00e04e0680e02c05810014050b00200700833800))))))))))
private theorem qce {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)+e<=0) (f6L:(2)*dq0+e+(-1)*r<=0) (f7L:(-2)*dq0+(-1)*e+r<=0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f9L:(-1)*a<=0) (f10L:(-1)*z<=0) (f11L:(-8)*dq1+g<=0) (f12L:k+(-1)*r+(-4)*u+w+z<=0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f14L:(-1)+(-1)*D<=0) (f15L:(-1)*D+(2)*dq2+(-1)*u<=0) (f16L:(-1)+(-2)*dq2+u<=0) (f17L:(-1)+a+(-2)*dq3<=0) (f18L:(4)*dq4+(-1)*u<=0) (f19L:(-3)+(-4)*dq4+u<=0) (f20L:(-1)+dq1+(-2)*dq5<=0) (f21L:(8)+(-1)*g<=0) (f22L:z<=0) (f23L:(-1)*e+v<=0) (f24L:g+(-1)*r<=0) (f25L:(-1)*i+(-2)*r+w<=0) (f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f27L:(-1)*M+(-1)*i<=0) (f28L:(-1)*cr<=0) (f29L:(-1)*mark<=0) (f30L:(-1)*pure<=0) (f31L:(-1)*out<=0) (f32L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f33L:M+a+(-2)*fer+(-1)*sy<=0) (f35L:(2)*dq6+e+(-1)*fer<=0) (f36L:(-2)*dq6+(-1)*e+fer<=0) (f37L:(-1)*sy<=0) (f38L:(-1)+sy<=0) (f39L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0) (f40L:(2)*dq7+fer+(-1)*r<=0) (f41L:(-1)+(-2)*dq7+(-1)*fer+r<=0) (f42L:(-1)+dq7+(-2)*dq8<=0) (f43L:(-1)+M+(-2)*dq9+(-1)*w<=0) (f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0) (f45L:(-1)*ch+(2)*dq9+w<=0) (f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f50L:(-2)+u<=0\/(3)+(-1)*u<=0) (f51L:(1)+dq3<=0\/(-1)*dq3<=0) (f53L:(-1)+u<=0\/(2)+(-1)*u<=0) (f54L:dq2<=0\/(1)+(-1)*dq2<=0) (f55L:(1)+dq6<=0\/(-1)*dq6<=0) (f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0) (f58L:v<=0\/(1)+(-1)*v<=0) (f59L:(-9)+k<=0\/(10)+(-1)*k<=0) (f60L:(-2)+(-1)*dq4+u<=0\/(3)+dq4+(-1)*u<=0) (f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer<=0\/(2)+dq6+(-1)*dq8+e+(-1)*fer<=0) (f63L:(-12)+w<=0\/(13)+(-1)*w<=0) (f64L:dq4<=0\/(1)+(-1)*dq4<=0) (f65L:dq5<=0\/(1)+(-1)*dq5<=0) (gecaseL:(1)+(-1)*g<=0) (enonL:(-1)*e<=0) (cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0) (iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0) (bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0) (syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0) (dq3LoL:(-1)*a+(2)*dq3<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq6LoL:(2)*dq6+(-1)*fer<=0) (dq6HiL:(-1)+(-2)*dq6+fer<=0) (dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0) (dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0) (dq8LoL:(-1)*dq7+(2)*dq8<=0) (dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zVU qi7 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f30L,f31L⟩⟩⟩,⟨⟨f32L,f33L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f43L⟩,⟨f44L,⟨f45L,f49L⟩⟩⟩⟩,⟨⟨⟨f50L,f51L⟩,⟨f53L,f54L⟩⟩,⟨⟨f55L,f57L⟩,⟨f58L,⟨f59L,f60L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f62L,f63L⟩,⟨f64L,f65L⟩⟩,⟨⟨gecaseL,enonL⟩,⟨cPaidL,⟨badL,iBitsL⟩⟩⟩⟩,⟨⟨⟨bBitsL,syBitsL⟩,⟨dq3LoL,⟨dq3RemL,dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨dq8LoL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zZ8:Lean.RArray ugQ.Formula:=(qR 21 (qR 10 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 4 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))))) (qR 7 (qR 6 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 8 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qR 9 (qF (qL (qM (-1) (qV 9)) (qN 0))) (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))))))) (qR 15 (qR 12 (qR 11 (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 13 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))) (qR 14 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))))) (qR 18 (qR 16 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qR 17 (qF (qL (qV 10) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))))) (qR 19 (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0))) (qR 20 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))))))) (qR 31 (qR 26 (qR 23 (qR 22 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 24 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qR 25 (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 25)) (qV 5)) (qM (-1) (qV 13))) (qN 0)))))) (qR 28 (qR 27 (qF (qL (qA (qA (qM (-2) (qV 25)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))) (qR 29 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 26))) (qM (-1) (qV 6))) (qN 0))) (qR 30 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 26))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))))))) (qR 36 (qR 33 (qR 32 (qF (qD (qL (qA (qN (1)) (qV 25)) (qN 0)) (qL (qM (-1) (qV 25)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))) (qR 34 (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))) (qR 35 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0)))))))))))))) (qR 39 (qR 37 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 22))) (qM (224) (qV 24))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qR 38 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0))))) (qR 40 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 22))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 22))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 41 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 25)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 25))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0)))))))))))
private noncomputable def xR5:ugQ.Proof:=(qT 20 24 0x800400084a0503c0b022008480083a008380302e0302c0382a06828008261802412020b801e3801c5801a0481610012048101180c020080400408802)
private noncomputable def qkL:ugQ.Proof:=(qS 17 (qT 19 25 0x602201090020e8041c0302e060580e0a83414008263004888083400f3801c300340a060440b0601211020220389c060100a0401030010540104800) (qS 30 (qT 13 3 0x40f103080e) (qS 33 (qS 37 (qS 32 xR5 (qT 18 23 0x300405a12a1042140f00848020e910380c0b8302c0e0a86828440998024f8080801ee0070f81618050f8105c030200868010e002)) (qS 32 xR5 (qT 18 23 0x300402a12c503c02120083a020e0302e0c0b0382a1a0a008266009120202007b801c12058601412041180c2c0282008100108802))) (qS 32 (qT 22 23 0x19004000c1080f03c088088018480060e80902e0240b00a82a04e0a0480240c80823801e2a00711001a032058320120320403400c0180200a00406400800800) (qS 31 (qT 20 24 0x4503e90040030420f03c22850018480183a228300902e0902c0a82a1382848024320201801ea801c0c816120140c8103400c2200a060080a00419002) (qT 20 24 0xc03e90040030420f03c018480183a06036060320902e0902c0a82a1382848024320201801ea801c0c816120140c8103400c1c00a0a0041900222800))))))
private theorem zYg {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:(-1)*v<=0) (f3L:(-1)+i+v<=0) (f4L:(-1)+e<=0) (f5L:(-1)*r<=0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f7L:(-1)*a<=0) (f8L:(-1)*z<=0) (f9L:(8)*dq0+(-1)*g<=0) (f10L:(-8)*dq0+g<=0) (f11L:k+(-1)*r+(-4)*u+w+z<=0) (f12L:(-1)+a+(-2)*dq1<=0) (f13L:(-1)+(-2)*dq2+n<=0) (f14L:(-1)+dq0+(-2)*dq3<=0) (f15L:(1)+(-1)*dq0<=0) (f16L:u<=0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0) (f18L:(-1)*D+(2)*dq2<=0) (f19L:(-1)*M+(-1)*i<=0) (f20L:(-1)*cr<=0) (f21L:(-1)*mark<=0) (f22L:(-1)*pure<=0) (f23L:(-1)*out<=0) (f24L:(-1)*fer+(-1)*i<=0) (f25L:(2)*dq4+e+(-1)*fer<=0) (f26L:(-2)*dq4+(-1)*e+fer<=0) (f27L:fer+(-1)*r<=0) (f28L:(-1)+M+(-2)*dq5+(-1)*w<=0) (f29L:(-1)*ch+(2)*dq5+w<=0) (f31L:(1)+dq1<=0\/(-1)*dq1<=0) (f32L:(1)+dq4<=0\/(-1)*dq4<=0) (f33L:dq2<=0\/(1)+(-1)*dq2<=0) (f35L:(1)+dq5<=0\/(-1)*dq5<=0) (gecaseL:(1)+(-1)*g<=0) (cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq1+(224)*dq3+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0) (iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0) (dq1LoL:(-1)*a+(2)*dq1<=0) (dq1RemL:(-1)*a+(2)*dq1<=0/\a+(-2)*dq1<=0\/(1)+(-1)*a+(2)*dq1<=0/\(-1)+a+(-2)*dq1<=0) (dq4HiL:(-1)+(-2)*dq4+fer<=0) (dq4RemL:(2)*dq4+(-1)*fer<=0/\(-2)*dq4+fer<=0\/(1)+(2)*dq4+(-1)*fer<=0/\(-1)+(-2)*dq4+fer<=0):False:=by
 exact ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) zZ8 qkL ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,⟨f8L,f9L⟩⟩⟩⟩,⟨⟨⟨f10L,f11L⟩,⟨f12L,⟨f13L,f14L⟩⟩⟩,⟨⟨f15L,⟨f16L,f17L⟩⟩,⟨f18L,⟨f19L,f20L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21L,f22L⟩,⟨f23L,⟨f24L,f25L⟩⟩⟩,⟨⟨f26L,f27L⟩,⟨f28L,⟨f29L,f31L⟩⟩⟩⟩,⟨⟨⟨f32L,f33L⟩,⟨f35L,⟨gecaseL,cPaidL⟩⟩⟩,⟨⟨badL,⟨iBitsL,dq1LoL⟩⟩,⟨dq1RemL,⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable def zZd:Lean.RArray ugQ.Formula:=(qR 49 (qR 24 (qR 12 (qR 6 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))))) (qR 9 (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 11 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 18 (qR 15 (qR 13 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 21 (qR 19 (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))))) (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qR 23 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))))))) (qR 36 (qR 30 (qR 27 (qR 25 (qF (qL (qV 9) (qN 0))) (qR 26 (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0))) (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))))) (qR 28 (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0))) (qR 29 (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0)))))) (qR 33 (qR 31 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qR 32 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0)))) (qF (qL (qA (qA (qM (4) (qV 26)) (qM (-1) (qV 5))) (qV 10)) (qN 0))))) (qR 34 (qF (qL (qA (qA (qA (qN (-3)) (qM (-4) (qV 26))) (qV 5)) (qM (-1) (qV 10))) (qN 0))) (qR 35 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))))))) (qR 42 (qR 39 (qR 37 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qR 38 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qF (qL (qM (-1) (qV 18)) (qN 0))))) (qR 40 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qR 41 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0)))))))))))))))))) (qR 45 (qR 43 (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))) (qR 44 (qF (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 20))) (qN 0))))))))))))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))))) (qR 47 (qR 46 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qR 48 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 73 (qR 61 (qR 55 (qR 52 (qR 50 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qR 51 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0)))))))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qA (qA (qN (-1)) (qM (2) (qV 7))) (qV 0)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))))) (qR 53 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qR 54 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)))))) (qR 58 (qR 56 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qR 57 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))))) (qR 59 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qR 60 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))))))) (qR 67 (qR 64 (qR 62 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qR 63 (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-1)) (qV 26)) (qV 10)) (qN 0)) (qL (qA (qA (qN (2)) (qM (-1) (qV 26))) (qM (-1) (qV 10))) (qN 0)))))) (qR 65 (qF (qD (qL (qA (qN (-1)) (qV 22)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 22))) (qN 0)))) (qR 66 (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))) (qR 70 (qR 68 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qR 69 (qF (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 29)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 29))) (qN 0)))))) (qR 71 (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)))) (qR 72 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 29) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 29))) (qN 0))))))))) (qR 85 (qR 79 (qR 76 (qR 74 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qR 75 (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0)))))) (qR 77 (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0)))) (qR 78 (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0))))))) (qR 82 (qR 80 (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))) (qR 81 (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0)))))) (qR 83 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qR 84 (qF (qD (qL (qA (qN (-8)) (qV 21)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0)))))))) (qR 91 (qR 88 (qR 86 (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0)))) (qR 87 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0))))) (qR 89 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 25))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qR 90 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))) (qR 94 (qR 92 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qR 93 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))))) (qR 96 (qR 95 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 97 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def zrE:ugQ.Proof:=(qT 14 4 0x61ea07e210080c)
private noncomputable def FYk:ugQ.Proof:=(qS 74 (qS 66 (qS 70 (qS 68 (qS 61 (qT 15 11 0x101e944618843068c0b880e1016302820490030802) (qT 14 11 0x207a622188442688302078812203880a8018802)) (qT 21 28 0xc44404623039129b40804404d014240600f005076004390022c0060dc0186a00430002160060a00304e01c2601a1203706c42032030180e00b0300440601e1ec0d1100381200836800)) (qS 30 (qT 22 27 0x4203c18e23035094cf0200050903d01e0050760021c8008b000c1b80186a0021800085800c1400304e00e130068480d00d81e8300e00b0620240600881e81e1ba0680200c02401036800) (qT 12 2 0x83c894))) (qT 21 28 0x12442068253181006d09a028481901e00a0ec008720045800c1b8030d4008600042c00c1400609c0384c034240640d83c0640c8301c016068090300440c81e1c40d0240486d01c1680a)) (qS 70 (qS 61 (qT 15 11 0x101e944618943068c0b880e101610246021c030802) (qS 68 (qT 17 12 0x1444281ea0100109a041d0a0c0503c201a04070602850102806) (qS 66 (qS 43 (qT 17 11 0xa1585108a07a80400426810742830140f08068101c180a) (qS 43 (qT 21 25 0x988562cc463502000c134190900143900a2c01e0dc0786a0143000a1601e0a00f04e08c26082120070745283803c1b4600b019054780201ec0d00c0385a008ac800) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qT 12 2 0x85688c) (qS 43 (qT 12 2 0x85680a) (qS 43 (qT 13 4 0x42b223213480e) (qS 43 (qT 12 2 0x85682e) (qS 43 (qT 15 3 0x215a040081a) (qS 43 (qT 12 2 0x856894) (qS 43 (qT 15 7 0xa159442488c1074a0d1817100a) (qS 62 (qT 21 27 0x19e1f00c0acf407a1444600a252201340a090008390042c00c0dc0306a008300041600c09c0704c068240020d9080643d030380160140a8600403d01e0700d220038240086d000) (qT 17 7 0xa1f05108208c8040020e84034100a)))))))))))) (qS 65 (qT 21 25 0x140822a04207a222a81004d09a028480021c8011600306e00c35002180010b0030500182700e1300d09015836124190e00b0050541802018c0d09a0383b01009004) (qT 15 8 0x5105223041d2834605c40294042806))))) (qS 51 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 61 (qT 21 27 0x3701e89c094078662e0461e0202400f0030720185800c1b8030d4030600182c0481402409c1504c138240240daa00580f02a4801104c0707203413016328090300301000c2f002) (qT 24 27 0x4c407a2bc04a00c86610c08cd6808016c08e0050720050b000506e00286a00506000505801e05001e04e02304c04104806503a00f03613103023002c01902a0f002013101e1f301a0b601029400805a004)) (qS 37 (qT 12 2 0x84a806) (qS 37 (qS 61 (qT 15 13 0x407a709462528471834605c407080b08125020a030c040802) (qT 21 27 0x3d01ea34094028660144a37c238020e4010b0008370021a8020c001058030280181380e0980d04833c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800)) (qS 68 (qS 66 (qT 19 27 0x92211e0440d04a050ccba230144a60078020e4042c008370086a020c00416030280604e0e098020d860187002c0a054c0088600f0e01a6d02410032b00324802) (qS 61 (qT 19 27 0x1401e8bc420d04a050cc6a230144a60078020e4042c008370086a020c00416030280604e0e098020db80160502a6004420070700d080164502410030300310802) (qT 17 12 0x503d0a220311900801047020e85060281e100d0404050102806))) (qS 31 (qS 61 (qT 20 28 0xda07a8403e678880d04a0286602894600781008e01072010b00106e0086a0106001058060500604e0704c008367002c0502a300222a81c0e01a2a816080100c00c120046d000) (qT 24 27 0x4c407a29403e04104a00c86610c08cd6808016c08e0050720050b000506e00286a00506000505801e05001e04e02304c06503a00f03613103023002c01902a0f002013101e1f301a0b601005a004028000)) (qS 61 (qT 14 10 0x81e8888225208e20d102e2070816404100c) (qT 23 26 0x7a03d04403e01a09400a198320464680800020e40042c00083700086a0020c00041600302800604e00e0980840e02381b03d0300e00580140a81801003d01e1360340100300900204c000)))))))))))) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 61 (qT 20 27 0x6e07a2704a018662e08c3c0800f0909007801872018b00906e0486a01858090500904e0a84c1384804836a802c0782a480220981c1c81a09816328120600c0400617802) (qS 79 (qT 22 26 0x1942787a07a1e21280086618e2333c080014240008720022c00306e0061a80085800c1400304e00e130068480d00d81e8300e00b03502a0600801e81e1ba0680200c10802009004) (qT 20 27 0x8f09ef407a4484a010660a090df08e01072010b00606e0306a01058060500604e0704c0d0482283a448343d0307002c42828300203d01e0e01a6f8102e80c8400812004))) (qS 37 (qT 12 2 0x84a806) (qS 37 (qS 61 (qT 15 13 0x407a709462528471834605c407080b08125020a030c040802) (qT 21 27 0x3d01ea34094010660144a028241be11c01072008580181b8060d401058030280181380e0980d04833c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800)) (qS 68 (qS 66 (qT 19 27 0x92211e0440d04a020ccba230144a0a090c00f0041c808580606e060d40416030280604e0e098020d860187002c0a054c0088600f0e01a6d02410032b00324802) (qS 61 (qT 20 27 0x6e07a270841384a018662e08c3c0800f0909007801872018b00906e0486a01858090500904e0a84c04836a802c0782a480220981c1c81a09816328120600c0400617802) (qT 17 12 0x503d0a220311900801047020e85060281e100d0404050102806))) (qS 66 (qS 89 (qS 61 (qT 20 28 0xda07a840b2678880d04a01066028940a090600781008e01072010b00606e0306a01058060500604e0704c008367002c0502a300222a81c0e01a2a816080100c00c120046d000) (qT 23 27 0x9881e8a505902084a0050cc2182335a04001909016c11c00a1c80145800f06e00f0d400a1600782800f04e0230980ca0e803c1b0988302300580320a83c01009881e1f303416c04016802014000)) (qS 61 (qT 15 13 0x407a41666210c4a508e3068c0b880e10161024a0414060802) (qT 21 27 0x3d01ea341660d04a0083300a25014120df08e008390042c00c0dc0306a0082c0181400c09c0704c33c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800))) (qT 20 25 0x648841e8880684a008660888c94080050900c08e00872008b00306e0186a00858030500304e0384c0403a018363802c0282a180201981a060104200809004))))))))))))))))))
private noncomputable def xij:ugQ.Proof:=(qT 17 10 0x30100908e041d0a0d06030281424080e03050102806)
private noncomputable def FDH:ugQ.Proof:=(qS 97 (qS 77 (qS 63 (qT 17 14 0x200fcf09a2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 zrE (qT 20 27 0x7a07a8309a010900309c0507600872008b0008600185c00858030500304e0384c0684836838028341e8300582e3802c180201e81e0701a01814418104200c9800609004))) (qS 73 (qT 14 7 0x109242690c3822886a217880e) (qS 64 (qS 63 (qS 61 (qS 74 (qS 66 (qS 70 (qT 15 11 0xa230c42407a3068c0b880e1016302820490030802) (qT 18 27 0xf88c0e252207a902003092042430078141d80872022c008600617008580c140304e0e13068480a0db802c60088281c2e068281642048080c1e008e000)) (qT 21 28 0x1244206825318100030923504d004240c80f005076004390062e801160008600042c00c1400609c0384c034240640d83c0640c8301c016068090300440c81e1c40d0240486a01c1500a)) (qS 66 (qS 51 (qT 14 4 0x219a09041b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 15 13 0x28663108625203d508e3068c0b880e10161024a0410030802) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 15 13 0x284a3108625203d508e3068c0b880e10161024a0410030802) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 15 13 0x204a3108625203d508e3068c0b880e10161024a0414060802) (qT 18 28 0x1a128086620253a07a0c248109a042430078021c808b00617008580c140304e0e1306834360bb802c0a0a9802222070701a22059381202038c0062a0085000)))))))))))))) (qT 18 28 0x142108094e81e83092042681090c01e00872022c008600617008580c140304e0e13068481a0d0d82ee00b0282a60088881c1c06888164e048080e30018a802))) (qT 14 4 0x61ea07e210880a)) (qS 65 (qS 61 zrE (qS 70 (qS 66 (qS 62 (qS 43 (qT 14 8 0x215887c81e909a20c081e203880a) (qS 43 (qT 21 25 0x3d0561543e1962300c1250a09a010480141d8020e4010b00083000c170020b0060500302701c1301a09000836420191c00b005054300200700d214038240086d000) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qT 12 2 0x85688c) (qS 43 (qT 12 2 0x85680a) (qS 43 (qT 13 4 0x42b223213480e) (qS 43 (qT 12 2 0x85682e) (qS 43 (qT 13 5 0x105643e2231068814) (qS 43 (qT 22 27 0x350561e81eb3c08000c248c409a004240050760021c8018ba0022c0008600021600305000c1380384c01a120340361080c81e8300e00b01802007a0786e81a1880381e00a02401036800) (qS 43 (qT 13 5 0x85643e223106902e) (qT 21 27 0x18158cf0f82888c7a03d01824a14134020900283b0041c802160010600182e0041600c09c0704c068240020d9080643d0303801600a0a8600403d01e0700d214038240086d000))))))))))) (qT 17 7 0xa1f05108208c8040020e84034100a)) (qT 22 27 0x368841e81e832882cf020003092310268010900021c8018ba0022c0008600021600305000c1380384c01a120340361080c81e8300e00b00282a0600801e81e1ba0686200e07802809004)) (qS 31 (qT 22 26 0x1080f86208c1e81e832882cf020003092004240008720022c0008600061700085800c1400304e00e130068480d00d81e8300e00b00282a0600801e81e1ba0680080c02401036800) (qT 22 26 0x880f83088c1e81ea3408000c248010900021c8008b00021800185c0021600305000c1380384c01a1201083808e0d81e8300e00b00282a0600801e81e1360680080c02401026000)))) (qS 70 (qT 15 8 0x9118a20841d2834605c40294042806) (qS 61 zrE (qS 31 (qS 51 (qT 14 4 0x219a09041b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a882) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 79 (qT 22 26 0x1942783684a0021984203e1e81e86208ccf020003092004240008720022c00185c0021600305000c1380384c01a1203403607a0c03802c0d40a81802007a0786e81a00203009004) (qT 23 27 0x43027801c3316403e6ac0f51702000a8490070902fe11c00e1c801c5800a85c0070b00541400a82701884c05b0901860e83dc1a0d58303100581d20a0540100d581e1790342fe0403500403f004)) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qT 23 27 0x821280143314a03e4c40f41a82300a0415f408001e1240142406a84700287200516001e1700142c00f05001e09c0461301b41d00c8341310604600b00641507802013103c3860683540802d004)))))))))))))) (qT 12 2 0x83e882)))))) xij))) (qS 64 (qS 74 (qS 66 (qS 61 (qS 70 (qT 15 11 0xa23203d18843068c0b880e1016302820490030802) (qS 30 (qT 22 27 0x4203c18823035094cf0200010903d01e00309c0141d8008720022c0008600061700085800c1400304e00e130068480d00d81e8300e00b0620240600881e81e1ba0680080c02401036800) (qT 12 2 0x83c894))) (qT 22 26 0x1e81e834894cf0200c40c2624240c509c0141d80087207a2e8008b01881a04405c00c1400304e00e13006848002118340361080c81e8300e00b01802007a0786e81a02401036000)) (qT 21 28 0x12442068253181006a0c26a8481901e0da138050760043905a2e8011603506800430080170010b0030500182700e1300d090190360f0190320c0700581a0240c0110320787103409012)) (qS 70 (qS 61 (qT 15 11 0x101e944618943068c0b880e101610246021c030802) (qS 50 (qT 14 4 0x21910c28240868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 14 7 0x86422310c2824109c21a085c) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 13 3 0x219111902e) (qT 22 27 0x360641e81e84d88c0102533c08057c30abf090220270008720022c0af8681101703605a00c1400304e00e130068480da118340361080c81e8300e00b00282a0600801e81e1ba06809004))))))) (qS 61 (qS 51 (qT 14 4 0x21990c28240868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 20 27 0x2704a018666e07a2988c3c08003090900780909c01872018b00485c01858090500904e0a84c1384804836a802c0782a480220981c1c81a09816328120180c0400617802) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 15 13 0x384a80f462528471834605c407080b08125020a030c040802) (qT 19 27 0x3412808335007a2f1180a2501048600780c138041c808580305c020b01814030270704c0106dc00b02815300221003838068400b228120201818018840117800)))))))))))))) (qS 31 (qS 79 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 22 25 0x3604a1902784203e1e81e86208ccf020001090004270008720022c00085c00c1400304e00e130068480021183403607a0c03802c0d20a81802007a0786e81a00603009004) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qS 42 (qT 12 2 0x854800) (qS 42 (qT 22 25 0x3605401a1286409e1080f87a07a1882333c0800042400109c0021c8008b00021700305000c1380384c0021183403607a0c03802c0d20a81802007a0786e81a00603009004) (qS 42 (qT 12 2 0x854806) (qS 42 (qT 12 2 0x85483e) (qS 42 (qT 16 10 0x854109e207a108c808008360830082a081e101a) (qS 42 (qT 22 24 0x2621502084a5280f82908cbf0200050900142703f08e00a1c8028b000a1700f05003c1381184c00a1181383a0280d91802c0320a87802020a0681f8100b4010ac800) (qS 42 (qT 12 2 0x85488c) (qS 42 (qT 13 4 0x42a423902080c) (qS 42 (qT 13 4 0x42a223211c810) (qS 42 (qT 12 2 0x85480c) (qS 42 (qT 20 26 0x678540d04a8403ef407a5c88c02894020900609c01072010b0010600305c01058060500604e0704c008363d0307002c0502a300203d01e0e01a0100c120046d000) (qS 42 (qT 16 7 0x854109e088c80800836082a101a) (qS 42 (qT 12 2 0x85482e) (qS 42 (qT 15 3 0x2152040081a) (qS 42 (qT 22 25 0x3205401a1284203e1e81e86208ccf020001090004270008720022c00085c00c1400304e00e130008460d00d81e8300e00b00282a0600801e81e1ba0680180c02401036000) (qS 42 (qT 13 3 0x215213c82a) (qT 21 26 0x60a80684a2101f1e81e8351195c080008480042704a11c0087200458002170060a00384c004230280e80406c1e8301c01600a0a8300401e81e1940d04a0401200804000))))))))))))))))))))))))) (qS 76 (qT 23 26 0x1f84c10909e34907cd581ea4604000709000e1385b423801c390038b00070b80541400a82701884c05b09000e1183041d0768341ab0606200b0398140a80201ab03c30a0685b408029808) (qS 41 (qT 12 2 0x852898) (qS 41 (qT 12 4 0x852808806804) (qS 41 (qT 14 9 0x1852226207a223083020788126023806) (qS 41 (qT 21 24 0x5b8291be2617e13d8c03e030480182728211c030720185800c170240a01204e0a82609c1200608c2a83a29c1a5400b0a1050900201500d282040a9018a5804) (qS 41 (qT 12 2 0x85288c) (qS 41 (qT 13 4 0x429423902080c) (qS 41 (qT 19 25 0x620526c1318027a101f7a07a02120042700439008b0010b80c14018270384c0d09002119701a1e830b905ce00b16c14180203d03c1c0680c063f004) (qS 41 (qT 17 9 0x28528040102381074201a10080403050102806) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 15 3 0x214a040081a) (qS 41 (qT 13 3 0x214a13c828) (qS 41 (qT 16 9 0x2852908e083a2834302e4810380c28082806) (qT 23 26 0xc42910909e2cb07cd581ea4604000709000e1385b423801c390038b00070b80541400a82702d84800708c1820e83b41a0d58303100581cc0a0540100d581e1850342da0403440403f004))))))))))))))) (qT 22 26 0x880f87a07a0c2232340800042400309c0021c8008b00021800185c0021600305000c1380384c01a1201083808e0d81e8300e00b00282a0600801e81e1360680080c02401026000))))) xij))
private noncomputable def FIP:ugQ.Proof:=(qS 71 (qS 78 (qS 77 (qS 61 (qT 15 13 0x407aa13460d1817101c202c6050409281050186021c030802) (qT 21 28 0x7a03d390268221380a076008390222f0021600106e00435012188090b4060500302701c1301a0900584633c1c0020d87a0607002c180100f40781c03403014390081d80323400c12004)) (qT 14 7 0x109a427208a41b886a217880e)) (qS 60 (qT 16 14 0x8078508e1834302e4026101c1016181408122810280c180838060802) (qS 72 (qS 77 (qS 73 (qT 15 11 0xc24b04818bc60dc61a841c0834205c20504042806) (qS 63 (qT 17 14 0x200fcf09a2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 zrE (qT 21 28 0x7a03d01424a0a1340a076008390042c0020dc0086a0083000a170020b0060500302701c1301a0906d0380281a0f40c01605c7002c180100f40781c03403014414082100326000c12004)))) (qS 64 FYk xij)) FDH))) (qS 73 (qT 14 7 0x1092423a08a41b886a217880e) (qS 72 (qS 60 (qT 20 28 0x740780f0904308e0f07601872018b00906e0486a0186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350122180e1b80a0e0061a0021f800) (qS 61 (qT 19 28 0xa00f5801e050483508e0a0ec041c808580606e060d404180082c060500c09c1c130682400836e00580a0a980110801c1c0342005914091a80e2d01418018840117800) (qS 64 (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 26 0x1e01f2e04428101b81e8284800872011600c1b80c3500860010b00c14018270384c0d090060d8dc183802c0505460080dc0f0981a03024080303c0205800) (qT 23 27 0x1160f80fc224800801e80f4028240880470010720021600181b8018350010600020b00181400302700704c01a0901220d84201903d0300e00580140a81801003d01e13c0342200380900204d800))))) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 22 26 0x2a028b800860a0240280760101c8040b00601b80c06a010180040580601401804e070130340480200e8148380a80d0540263000801501c05405822014212048540060f200832000) (qT 21 27 0x2a02885012028076020390102c0300dc0c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000)))))) (qS 97 (qS 60 (qT 20 28 0x74078090c34308e0f08a0f07601872018b00486a0186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350122180e1b80a0e0061a0021f800) (qS 68 (qT 19 28 0x78111801e03061dd08e14114141d80839010b0060d404180082c060500c09c1c13068240083618061c00b01415300221803c38069b4092e80e5501492023d40324802) (qS 63 (qT 24 29 0x80807e1f08884200780420c30fc08e06e08a03707600b07200b0b002106a00b06000b05804205004204e04d04c08f0482020420058362540324d002c01b82a2100220fd81c09a01a0fd8160d601207e00e0100022f3000) (qS 61 zrE (qS 64 (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 26 0x1e01f2e04428101b81e818618508a010e4022c00c3500860010b00c14018270384c0d090060d8dc183802c0505460080dc0f0981a03024080303c0205800) (qT 23 27 0x1160f80fc224800801e80f401830c8804700a08a0020e40042c0018350010600020b00181400302700704c01a0901220d84201903d0300e00580140a81801003d01e13c0342200380900204d800))))) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 22 26 0x2a028b8008606030c2808a0a01d8040720102c00c06a010180040580601401804e070130340480200e8148380a80d0540263000801501c05405822014212048540060f200832000) (qT 21 27 0x2a0288301862808a1403b0101c8081600c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000)))))))) (qS 68 (qS 60 (qT 20 28 0x7407803090090923a08e0f07601872048ba018b00186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350121d00e1700a0e0061a0021f800) (qT 19 28 0xc00f0f0220104806092ae11c141d80839030ba0216004180082c060500c09c1c13068240083618061c00b01415300221803c38069b4092b80e4f01492023d40324802)) (qS 64 (qS 31 (qS 79 (qT 21 25 0x2809e0f81f5502003d1100109001849128238010e4018ba00458002180010b0030500182700e1300d09015836118190e00b02d0541802018c0d0940381200836800) (qS 62 (qT 19 25 0x2487c4213d080f8f4440109006124042380439008b0010c006170042c030500609c0e13034240f0343d05ce00b07014180200e03402038480236800) (qS 90 (qS 63 (qS 60 (qT 21 28 0x8003c05a1f00a13c1b088028490041c8021600106e00435004180050b801058030280181380e0980d0480041b1c00b00505480026180100800701c03420016108090060301e0041c000) (qT 22 27 0x120078aa01f8018b40f01f01e09e1322200609000c1c8030b0006168120500481381504c09c120048462a8108018340180b95002c2400885b81c0a80685b81618c0489e00a0b40084f800)) (qS 61 zrE (qT 22 26 0x1d81e82b8b41000faf40802b43095b0900021c8008b015a1a02b85a00c1400304e00e130068480b01180103a0b60d81d8300e00b00282a0600801d81e1960680081202201004800))) (qS 63 (qS 60 (qT 21 28 0x8003c0042d42d0f80509e0d844014248020e4010b0008370021a8050b801058030280181380e0980d0480041b1c00b00505480026180100800701c03420016108090060301e0041c000) (qT 21 28 0x4803c5201f80316a1987c0784f090220061200909200c390122e803160018580482802413815098138482902100c0d00f05ca802c240110ae0702a0342b81618c091300282d0042a000)) (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 61 zrE (qT 21 26 0x3700f4b58447801f1e0200040e4020b0010370041a8010c40085a060280301381c0981a048014230220d8dc060e002c05015180080dc03c2b01a030090200303c00816000))))))))) (qT 22 25 0x1e83e8902002088800c2400909228c238018720062c001860012170018580241400904e02a1301384808c0d8500322a00b00782a1200805981a0760485180e00a00866000)) (qS 67 (qT 13 3 0x421910082c) (qS 85 (qS 80 (qT 20 24 0x380a0e00860a08a0a07601072010b00606e0306a0106001058060500604e0704c0d0480203a0983807034300200701a050141e8121c0060c80210000) (qT 16 10 0x80a030aa08380834101808141810180c08082806)) (qS 81 (qT 22 27 0x1300a21642aaa00860782281e07600c1c8030b00481b80906a00c180030580481401204e0541302704804e0d0980262400802601c0980580d8141ba0482c80e0820282e0060e200831800) (qT 21 27 0x2a02885011428076020390102c0300dc0c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000))))))))))
private noncomputable def xfC:ugQ.Proof:=(qT 20 21 0x3a0b3f407a3887c0607601072010b0060500604e0704c0d0482f838010363d0307002c0202a300203d01e0e01a0500c120043d800)
private noncomputable def Flw:ugQ.Proof:=(qS 63 (qS 77 (qT 17 14 0x1e135007e2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 (qS 60 (qT 21 22 0x2e80f0190760143900a2c01e0a00f04e08c26082120480684d02e8c0162e8098f00402e81c1180d0ba0584302863812064061100186d00413000) (qS 64 (qS 74 (qS 66 (qS 70 (qT 15 11 0xa230c42407a3068c0b880e1016302820490030802) (qT 18 22 0x442303894a02030078881e85076021c808b00c140304e0e13068480c0db802c60088281c30068281642048280c1e008e000)) (qT 21 23 0x9221034129900803203c1b42680a0ec008720045800c1400609c0384c034240660d83c0640c8301c016068090300440c81e1c80d0240486d01c1600a)) (qS 66 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qS 71 (qT 15 13 0x508e50946210c4a407a3068c0b880e10161024a0410030802) (qT 20 23 0x5c08e48080900786e07a01872018b0090500904e0a84c1384806036a802c0782a480220981c1e01a09816328122e00e2680a040061780227000)) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 21 22 0x88094218947803c4c81e8320ec028720145803c1401e09c1184c104240900d09a05d1802c3c0110ba070460342e81631c090320306d00413000) (qT 21 23 0x8212834128f00788f03d064268320ec028720145803c1401e09c1184c0e41a0f80ba300587802214c0e08c0685302c61012064070e8018680041a800))))))))) (qT 21 23 0x6a21034128f00788f03d064268320ec028720145803c1401e09c1184c104240720d07c05d1802c3c0110a60704603429816308090320387400c34002))) (qT 22 22 0x9a0200f00784c81e81907600a1c8028b003c1400f04e046130208480900d11802c1e00882e81c0a80602e81608605063812032030440060da00813000))) (qT 14 4 0x61ea07e210880a))) (qS 68 (qS 61 zrE (qS 77 (qT 14 10 0x426a07a222083820c081e204080c2022806) (qS 64 (qT 17 12 0x80400426940f42888041d0a0c0503c201a04070602850102806) (qT 21 19 0x4402005d11005076004390022c0060a00304e01c2601a120210683802c0c01006c0602002826812014060d00211800c1d802)))) (qS 66 (qS 77 (qT 16 8 0x909a2884083a2834302e28144810380c) (qS 62 (qS 61 zrE (qS 43 (qT 14 8 0x215a07a21f109a20c081e203880a) (qS 43 (qS 89 (qT 18 20 0xd02c9e856581f2109a101d80872022c030500c138384c1a120e032040bb802c020a980201c069080e240136800) xfC) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qS 89 (qT 19 21 0x420b25f0ade81e9a03e03076010e4022c018280304e070981a120041b1e83070058040a8c0101e81e0e0340a030480236800) xfC) (qS 43 (qT 12 2 0x85680a) (qS 43 (qS 89 (qT 19 22 0x210592d056f40f4d01f2f84d03076010e4022c018280304e070981a120041b1e83070058040a8c0101e81e0e034be038480236800) xfC) (qS 43 (qT 12 2 0x85682e) (qS 43 (qS 30 (qT 19 22 0x2101e5a056f40f5841f0284d05076010e4022c018280304e070981a121641a1e8307005860080f40f0701a580280a038480236800) (qT 19 21 0x2e83cbe0ade81eb1c3e05076010e4022c018280304e070981a121781a1e8307005860080f40f0701a0501908020480278800)) (qS 43 (qS 64 (qT 22 22 0xd00200350561e81e8c709a0141d8008720022c00305000c1380384c01a120348361080c81e8300e00b01802007a0786f01a18e0381f00a02401036800) (qT 22 21 0x2f80801e81e86387c0141d8008720022c00305000c1380384c01a1202f03407a0c03802c0600801e81e1600602e81400a0304200802401078800)) (qS 43 (qS 31 (qT 19 22 0x2101f2e856f40f5841f0284d00872011600c14018270384c0d090b20d0f4185a02e700580a0a8c0101e81e0e0340a038480236800) (qT 12 2 0x83e856)) (qS 70 (qT 20 22 0x1508c030567a07a3407c8909a0307600872008b00304e0384c0684800836420321e8303802c0102a180201e81e0701a4480e0900436800) (qS 89 (qT 19 21 0x420b25f1180c15bd03d3407c060ec021c804580304e070981a120041b1e83070058040a8c0101e81e0e0340a030480236800) (qT 20 21 0x3a0b306056f407a3887c0607601072010b00604e0704c0d0482f838010363d0307002c0202a300203d01e0e01a0500c120043d800)))))))))))))) (qS 64 (qS 65 (qT 18 8 0x820b0080121f02884020e8203618068100a) (qS 71 (qS 31 (qS 61 (qT 14 8 0x81e908e21f08882070816204080c) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 16 8 0x384a908e28822884083a2834302e4810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a882) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qT 21 22 0x270956e07a6301f54c238d91046088400c390062c0120a00904e054260d00e8cd0685b8305401601e0a8900405b81e0a80d2a6040920181b004)))))))))) (qT 12 2 0x83e882)) (qS 61 zrE (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 21 0x3c03e5c089b81e8c04000872011600c14018270384c0d090080d8dc183802c0505460080dc0f0a01a030240a0303c0205800) (qT 12 2 0x83e882)))))))) (qS 67 (qT 13 3 0x421910082c) (qS 80 (qT 20 19 0x400a0e00860a07601072010b0060500604e0704c0d0480283a0803807034300200801a060141e812160060c8020f000) (qS 81 (qT 22 22 0x5d0289500a08c02181907600a1c8028b003c1400f04e046130208480900d0ba0261e00802e81c0a80602e81608605063812032030440060da00813000) (qS 83 (qT 21 23 0x16829a401441e0760183900c2c0240a01204e0a82609c1202c074198381481a0900c2a0058900221200f0a80684c02849812168080400302700419000) (qT 19 20 0x2414c281d80839010b00c0a01813838260d04802074260e0081a7002c6004038068f4090900e0c01470018640115000)))))))) (qS 75 (qT 18 19 0x1d09680211e888141d80872022c030500c138384c1a1216838020d0202ee00b180201c068280c600189004) (qS 65 (qS 64 (qS 77 (qT 13 4 0x84d225902080c) (qT 21 20 0x284d56020028104240963c44207a220010e4008b00182800c13807098068480b01b0e00b005054180201900d00a0388401009004)) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 20 21 0x300a2e0086100840a07601072010b0060500604e0704c0d0480a8380603418026300200601c0601605014218120500c2c0060f802) (qT 20 22 0x480a22a0841407602072020b00c0500c04e0e04c1a0480203a208380203409030e002c240223c0200901e1c01a388120600c5c00614802)))) (qS 70 (qT 15 8 0x9118a20841d2834605c40294042806) (qS 64 (qS 79 (qT 21 19 0xa027ab01002688c3c44207a220010e4008b00182800c13807098068480b01b0e00b02d054180201900d00a0308401009004) (qS 71 (qT 20 20 0x9c08e5f09efe0845b88801872018b0090500904e0a84c138481583a29834a802c28028480201501a4e0102a80cc60081b004) (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qT 19 20 0x1d08814238184f4008421110021c80458030500609c0e13034240083670058040a8c0100701a0e0240a039300402004)))))) (qS 67 (qT 13 3 0x421910082c) (qT 21 19 0x480218621042b0840183900c2c0240a01204e0a82609c1201f07425034080193000b01e054900200c00d16e0481c01025802)))))))))
private noncomputable def qop:ugQ.Proof:=(qS 57 (qS 59 (qT 13 3 0x41d9054814) (qS 69 FIP (qS 67 (qS 90 (qS 71 (qT 15 12 0x411c22d2045206c20d021684230814202040304040806) (qT 21 25 0x2308e06c5a600218d41140a076008390042c0680d81a06806c2d0181400c09c0704c0682403a1181906c0a032980160c00804c0341e81208c0700e0281900415000)) (qS 78 (qS 60 (qT 21 27 0x5701e09e1380508a0c83b00a1c84f178028b00a8310541681e0a00f04e08c260821202f08c22034234174600b15c04c7802015c0e08c0685702c34814310090280307c00c35002) (qT 22 28 0x1801e0c509cf002192808a0281d80107218a2f0010b024c1b04986815a1885685a0181400604e01c1300d04815e1181e8360300c25002c0c00880c01e128068370140620480400c08802006802)) (qS 31 (qS 50 (qT 14 4 0x219208a41b0868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 21 25 0x178640501f0dc2730010cb008a008390042c0ae0d82b8680443106e170110b4060500302701c1301a090098460641b4c00b00a054300201300d07a048190041a000) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 22 23 0x918640c80f80a08a0141c8050b000a1880285a0781401e04e08c1304104801e1180803a05a0d8db02e8c00b01902a3c00804601a2620480400c0fa00882000) (qT 12 2 0x8648b5)))))) (qS 50 (qT 14 4 0x219208a41b0868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 21 25 0x2086404c1f1742700216b80086580450041c8021605706c15c340ba170020b0060500302701c1301a0900c836050194c00b00a054300201300d07a0481900423800) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 20 24 0x580641083e02072020b00206e0106a008620085a0c0500c04e0e04c1a0480284619036140328002ee002c0a02a600201c01a3d0121c00c1900244800) (qT 12 2 0x8648b5))))))))) (qS 80 (qT 23 24 0x3401415002181e03b00607200c1600181b8018350018620030b40901401202702a04c09c09001e1180601d03403804a0684800801a00d02081416e0242500182580105d800) (qS 78 (qS 81 (qT 23 28 0x580144274271280504600860640ec0141c82745e0050b000a0dc00a1a81443102885a03c0a00781381182604104805b08c1160d0b00130f00200b00381280602c00b0690141890240500303f00306a802) (qT 19 28 0x4014564270503b0107259178042c008370086a2d0c45a16830280604e0e09834120bc23120380106c100c38016100224004010078700d150143902410031b0030a802)) (qS 81 (qT 23 28 0x580144064271280504600860640ec0141c80285800506e0050d40141800642e00505803c0a00781381182604104808b0685800987801005801c0940301600581dc0a0c481200f0181f80183540102d800) (qS 74 (qS 83 (qS 51 (qT 14 4 0x219a08a41b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 19 28 0x270cc802980c4a600a202138281d80839010b0020dc021a8042e060500c09c1c1306824010463c070020d860187002c6004430078700d188122002158018340116800) (qS 51 (qT 24 27 0x1890660c78943d00a2ac00a01c00860020720020b000206e00106a00086200085a00c05000c04e00e04c01a0480028460d003607a03000a02a18802406002207a01e15801800800c108008024004368800) (qS 91 (qT 20 28 0x400b70206602094400a20a09c1407602072020b00206e0106a0505c020580c0500c04e0e04c1a0480183a1f8380203408030e002c600220801e1c01a390125a006150022c000) (qT 22 29 0x1880b6008199c80a6f402880a09c0501d8020720082c00206e0041a80505c0081600c0500301380e04c0681200583a2fa0e00a0341e80c0e002c1800887a01e07006806014390040dc00c7c801824004))))))) (qS 84 (qT 22 28 0xf002a0940a607e250600a20042700a0760041c8008ba0042c00106e0021a8060500181380704c0341200104607a0d8220320300c25002c0c00880c01e128068188121280382400a01a00834800) (qT 22 24 0x8002a00609c0f01d8060720182c00606e00c1a80305c0901402404e0a81304e0480181180a83a0e20e0220346800b1200200d00681c0142dc048a600612c00862000))) (qS 83 (qT 21 29 0x600a611c4a4802881e1381e0760183900c2c0060dc0186a0183001e170060b012050090270541304e0901583a0cc1c0a60d0480615002c48011090078540344981218008026030270041b800) (qS 73 (qS 95 (qS 50 (qT 13 5 0x86484942990bc80e) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 12 3 0x8648bf85c) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 22 28 0x128190348bf1a4248600a2940280e00860041c8010b00041b80086a06a1881a85a0181400604e01c1300d04806e1181e8360300c00502a0c00880c01e128060188120100302200801a0083c000) (qT 19 26 0xb432288bfb212440298d04a0107202160041b804350405e2d0b41814030270704c1a0905e118601c00836e0058140a980100e01a3d0242003930030c802)))))) (qS 51 (qT 13 5 0x86684942990bc80e) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 12 3 0x8668be85e) (qS 51 (qT 22 28 0x1281986909218028a500a0380218010720d22f0010b00041b80086a06a1881a85a0181400604e01c1300d04806e1181e8360300c00502a0c00880c01e128060188120100302200801a00886000) (qS 84 (qT 22 29 0x2b00a80242f847092184298600a20041c8010b00041b80086a0481882c85e048168060500181380704c034120130460220e0160360300c1c802c0140a8300220300783901a0620483080e01a0081a000) (qT 22 25 0x3000a80241983b8be1de2502d09c0241c8090b00241b80486a094178090580d81403604e0fc130750480920e8168381720d27002c0b40a9b0020138069128121c200872800)))))))) (qS 84 (qT 21 28 0xd80540142486214c600a2008390042c0020dc0086a0083000a170020b0060500302701c1301a0900583a0181b0880c8180614802c028150c00881803c2901a0c4090620380d0041a000) (qT 22 25 0x3000a80b42484a8941681d80907205a2e8090b00241b80486a024180090580d81403604e0fc130750480920e8168381720d27002c6c00804e01a44a0482500a1c200872800))))))))))) (qS 59 (qT 13 3 0x41d9054814) Flw))
private theorem zZj {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)*e<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f10L:(-1)*a<=0) (f11L:(-1)*z<=0) (f12L:(8)*dq1+(-1)*g<=0) (f13L:(-8)*dq1+g<=0) (f14L:k+(-1)*r+(-4)*u+w+z<=0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f16L:(-1)+(-1)*D<=0) (f17L:(-1)*D+(2)*dq2+(-1)*u<=0) (f18L:(2)*dq2+(-1)*u<=0) (f19L:(-1)+(-2)*dq2+u<=0) (f20L:(-1)*a+(2)*dq3<=0) (f21L:(-1)+a+(-2)*dq3<=0) (f23L:(-1)+dq1+(-2)*dq4<=0) (f24L:(8)+(-1)*g<=0) (f25L:z<=0) (f26L:(-1)*e+v<=0) (f27L:a+(2)*g+(-1)*r+(-1)*w<=0) (f28L:(-1)*a+(-2)*g+r+w<=0) (f29L:(-1)*i+(-2)*r+(4)*v+w<=0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0) (f31L:v<=0\/(1)+(-1)*a<=0) (f32L:v<=0\/(-1)+a<=0) (f33L:(4)*dq5+(-1)*e+u<=0) (f34L:(-3)+(-4)*dq5+e+(-1)*u<=0) (f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f36L:(-1)*M+(-1)*i<=0) (f37L:(-1)*cr<=0) (f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (f39L:(-1)*mark<=0) (f40L:(-1)*pure<=0) (f41L:(-1)*out<=0) (f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0) (f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0) (f44L:(-6)+k<=0\/(8)+(-1)*k<=0\/(-5)+r<=0\/(7)+(-1)*r<=0\/(1)+e<=0\/(1)+(-1)*e<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/a<=0\/(2)+(-1)*a<=0\/(1)+(-1)*out<=0) (f45L:(-1)*M+(-1)*a+(2)*fer+sy<=0) (f46L:M+a+(-2)*fer+(-1)*sy<=0) (f47L:(2)*dq6+e+(-1)*fer<=0) (f48L:(-2)*dq6+(-1)*e+fer<=0) (f50L:(-1)*sy<=0) (f51L:(-1)+sy<=0) (f52L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0) (f53L:(-1)*fer+r<=0\/g<=0\/(2)+(-1)*e<=0\/e<=0\/(-1)+(2)*g+i+(-1)*r<=0\/(1)+(-1)*sy<=0) (f54L:(2)*dq7+fer+(-1)*r<=0) (f55L:(-1)+(-2)*dq7+(-1)*fer+r<=0) (f56L:(-1)*dq7+(2)*dq8<=0) (f57L:(-1)+dq7+(-2)*dq8<=0) (f58L:(-1)+M+(-2)*dq9+(-1)*w<=0) (f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0) (f60L:(-1)*ch+(2)*dq9+w<=0) (f65L:(1)+dq3<=0\/(-1)*dq3<=0) (f66L:dq2<=0\/(1)+(-1)*dq2<=0) (f67L:(-2)+u<=0\/(3)+(-1)*u<=0) (f68L:(-11)+w<=0\/(12)+(-1)*w<=0) (f71L:(-1)+dq5+u<=0\/(2)+(-1)*dq5+(-1)*u<=0) (f73L:(-1)+dq1<=0\/(2)+(-1)*dq1<=0) (f74L:(-2)+a<=0\/(3)+(-1)*a<=0) (f75L:i<=0\/(1)+(-1)*i<=0) (f76L:dq4<=0\/(1)+(-1)*dq4<=0) (f79L:(-5)+k<=0\/(6)+(-1)*k<=0) (f81L:(-1)+dq8<=0\/(2)+(-1)*dq8<=0) (f83L:(-6)+r<=0\/(7)+(-1)*r<=0) (f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f86L:dq8<=0\/(1)+(-1)*dq8<=0) (f88L:dq6<=0\/(1)+(-1)*dq6<=0) (f89L:a<=0\/(1)+(-1)*a<=0) (f90L:(-5)+r<=0\/(6)+(-1)*r<=0) (f91L:b<=0\/(1)+(-1)*b<=0) (f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0) (f93L:(1)+dq6<=0\/(-1)*dq6<=0) (f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0) (f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0) (f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0) (f97L:(-16)+r<=0\/(17)+(-1)*r<=0) (f101L:(-8)+dq0<=0\/(9)+(-1)*dq0<=0) (f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0) (f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0) (gecaseL:(1)+(-1)*g<=0) (rnonL:(-1)*r<=0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq4+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0) (vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0) (syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq6LoL:(2)*dq6+(-1)*fer<=0) (dq6HiL:(-1)+(-2)*dq6+fer<=0) (dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0) (dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0) (dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0):False:=by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zZd qop ⟨⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨f3L,⟨f4L,f5L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,⟨f13L,f14L⟩⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f20L⟩⟩,⟨f21L,⟨f23L,f24L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25L,⟨f26L,f27L⟩⟩,⟨f28L,⟨f29L,f30L⟩⟩⟩,⟨⟨f31L,⟨f32L,f33L⟩⟩,⟨f34L,⟨f35L,f36L⟩⟩⟩⟩,⟨⟨⟨f37L,⟨f38L,f39L⟩⟩,⟨f40L,⟨f41L,f42L⟩⟩⟩,⟨⟨f43L,⟨f44L,f45L⟩⟩,⟨⟨f46L,f47L⟩,⟨f48L,f50L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f51L,⟨f52L,f53L⟩⟩,⟨f54L,⟨f55L,f56L⟩⟩⟩,⟨⟨f57L,⟨f58L,f59L⟩⟩,⟨f60L,⟨f65L,f66L⟩⟩⟩⟩,⟨⟨⟨f67L,⟨f68L,f71L⟩⟩,⟨f73L,⟨f74L,f75L⟩⟩⟩,⟨⟨f76L,⟨f79L,f81L⟩⟩,⟨f83L,⟨f84L,f86L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f88L,⟨f89L,f90L⟩⟩,⟨f91L,⟨f92L,f93L⟩⟩⟩,⟨⟨f94L,⟨f95L,f96L⟩⟩,⟨f97L,⟨f101L,f102L⟩⟩⟩⟩,⟨⟨⟨f103L,⟨gecaseL,rnonL⟩⟩,⟨badL,⟨vBitsL,syBitsL⟩⟩⟩,⟨⟨dq2RemL,⟨dq3RemL,dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem zWw
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (puren:0<=pure)
 (outn:0<=out)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (pu1:i=0->v=0->k=7->r=7->e=1->w=12->g=8->a=3->1<=pure)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (sy1:fer<r->0<g->e=1->r<2*g+i-1->sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch):
 0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*D)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*cr+(7)*mark+(6)*pure+(6)*out+(1)*ch:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)*e<=0:=znz en
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:(-1)*r<=0:=wxQ rn
  have f10L:(-1)*i+(-1)*k<=0:=zyS ki
  have f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f12L:(-1)*a<=0:=wlr an
  have f14L:(8)*dq1+(-1)*z<=0:=by clear*-zd;omega
  have f15L:(-8)*dq1+z<=0:=by clear*-zd;omega
  have f16L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f18L:(-1)+(-1)*D<=0:=wpp lo
  have f19L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f21L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f23L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f26L:(-15)+(-16)*dq5+g<=0:=by clear*-;omega
  have f27L:(-1)*g<=0:=zxs g0
  have f28L:g<=0:=zvL g0
  have f29L:(-1)*i+(-1)*r+w<=0:=zvX wi
  have f32L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f33L:(-1)*cr<=0:=wlx crn
  have f34L:(-1)*mark<=0:=wlE markn
  have f35L:(-1)*pure<=0:=wls puren
  have f36L:(-1)*out<=0:=wxX outn
  have f37L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f38L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f39L:(2)*dq7+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f40L:(-2)*dq7+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f42L:(-1)*sy<=0:=wu2 syLo
  have f43L:(-1)+sy<=0:=wvf syHi
  have f48L:(-1)+M+(-2)*dq10+(-1)*w<=0:=by clear*-;omega
  have f49L:(-1)*ch+(2)*dq10+w<=0:=by clear*-contact2;omega
  have f52L:(1)+dq0<=0\/(-1)*dq0<=0:=by clear*-;omega
  have f54L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f57L:(1)+dq5<=0\/(-1)*dq5<=0:=by clear*-;omega
  have f62L:(-1)+k<=0\/(2)+(-1)*k<=0:=by clear*-;omega
  have f70L:(2)+dq10<=0\/(-1)+(-1)*dq10<=0:=by clear*-;omega
  have f72L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f73L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f74L:(1)+dq7<=0\/(-1)*dq7<=0:=by clear*-;omega
  have f77L:k<=0\/(1)+(-1)*k<=0:=by clear*-;omega
  have f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0:=by clear*-;omega
  have f86L:dq0<=0\/(1)+(-1)*dq0<=0:=by clear*-;omega
  have f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0:=by clear*-;omega
  have f95L:dq3<=0\/(1)+(-1)*dq3<=0:=by clear*-;omega
  have f97L:(1)+dq10<=0\/(-1)*dq10<=0:=by clear*-;omega
  have f99L:(-2)+k<=0\/(3)+(-1)*k<=0:=by clear*-;omega
  have badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-26)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0:=by
   clear*-bad g0
   omega -splitDisjunctions
  have bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0:=by
   clear*-ii bi bn vn iv
   omega
  have rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0:=by
   clear*-vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq7LoL:(2)*dq7+(-1)*fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq7HiL:(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0:=by
   clear * -
   unfold dq7
   omega
  have dq10RemL:(-1)*M+(2)*dq10+w<=0/\M+(-2)*dq10+(-1)*w<=0\/(1)+(-1)*M+(2)*dq10+w<=0/\(-1)+M+(-2)*dq10+(-1)*w<=0:=by
   clear * -
   unfold dq10
   omega
  exact @zZy i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f21L f23L f26L f27L f28L f29L f32L f33L f34L f35L f36L f37L f38L f39L f40L f42L f43L f48L f49L f52L f54L f57L f62L f70L f72L f73L f74L f77L f84L f86L f92L f95L f97L f99L badL bBitsL rBitsL dq2RemL dq3RemL dq7LoL dq7HiL dq7RemL dq10RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have cPaid:cr>=(if 0<g/\e=1/\0<a/\i=0/\v=0 then 1 else 0):=by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon:0<=e:=en
  have f23:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear*-sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase:0<g:=by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)+e<=0:=wnu eu
  have f6L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f7L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f9L:(-1)*a<=0:=wlr an
  have f10L:(-1)*z<=0:=wpn zn
  have f11L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f12L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f14L:(-1)+(-1)*D<=0:=wpp lo
  have f15L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f16L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f17L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f18L:(4)*dq4+(-1)*u<=0:=by clear*-;omega
  have f19L:(-3)+(-4)*dq4+u<=0:=by clear*-;omega
  have f20L:(-1)+dq1+(-2)*dq5<=0:=by clear*-gd;omega
  have f21L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f22L:z<=0:=wxx zz
  have f23L:(-1)*e+v<=0:=by
   clear*-f23
   omega -splitDisjunctions
  have f24L:g+(-1)*r<=0:=by clear*-far;omega
  have f25L:(-1)*i+(-2)*r+w<=0:=by clear*-far;omega
  have f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f27L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f28L:(-1)*cr<=0:=wlx crn
  have f29L:(-1)*mark<=0:=wlE markn
  have f30L:(-1)*pure<=0:=wls puren
  have f31L:(-1)*out<=0:=wxX outn
  have f32L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f33L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f35L:(2)*dq6+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f36L:(-2)*dq6+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f37L:(-1)*sy<=0:=wu2 syLo
  have f38L:(-1)+sy<=0:=wvf syHi
  have f39L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0:=by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f40L:(2)*dq7+fer+(-1)*r<=0:=by clear*-;omega
  have f41L:(-1)+(-2)*dq7+(-1)*fer+r<=0:=by clear*-;omega
  have f42L:(-1)+dq7+(-2)*dq8<=0:=by clear*-;omega
  have f43L:(-1)+M+(-2)*dq9+(-1)*w<=0:=by clear*-;omega
  have f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0:=by clear*-contact1;omega
  have f45L:(-1)*ch+(2)*dq9+w<=0:=by clear*-contact2;omega
  have f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f50L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f51L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f53L:(-1)+u<=0\/(2)+(-1)*u<=0:=by clear*-;omega
  have f54L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f55L:(1)+dq6<=0\/(-1)*dq6<=0:=by clear*-;omega
  have f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0:=by clear*-;omega
  have f58L:v<=0\/(1)+(-1)*v<=0:=by clear*-;omega
  have f59L:(-9)+k<=0\/(10)+(-1)*k<=0:=by clear*-;omega
  have f60L:(-2)+(-1)*dq4+u<=0\/(3)+dq4+(-1)*u<=0:=by clear*-;omega
  have f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer<=0\/(2)+dq6+(-1)*dq8+e+(-1)*fer<=0:=by clear*-;omega
  have f63L:(-12)+w<=0\/(13)+(-1)*w<=0:=by clear*-;omega
  have f64L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f65L:dq5<=0\/(1)+(-1)*dq5<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have enonL:(-1)*e<=0:=by
   clear*-enon
   omega -splitDisjunctions
  have cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   clear*-cPaid
   split at cPaid<;>omega
  have badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0:=by
   clear*-ii bi bn vn iv
   omega
  have bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0:=by
   clear*-ii bi bn vn iv
   omega
  have syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0:=by
   clear*-syLo syHi
   omega
  have dq3LoL:(-1)*a+(2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq6LoL:(2)*dq6+(-1)*fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6HiL:(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0:=by
   clear * -
   unfold dq7
   omega
  have dq8LoL:(-1)*dq7+(2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  have dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  exact @qce i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f33L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f49L f50L f51L f53L f54L f55L f57L f58L f59L f60L f62L f63L f64L f65L gecaseL enonL cPaidL badL iBitsL bBitsL syBitsL dq3LoL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8LoL dq8RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have cPaid:cr>=(if 0<g/\e=1/\0<a/\i=0/\v=0 then 1 else 0):=by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have gecase:0<g:=by omega
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:(-1)*v<=0:=wn9 vn
  have f3L:(-1)+i+v<=0:=wmw iv
  have f4L:(-1)+e<=0:=wnu eu
  have f5L:(-1)*r<=0:=wxQ rn
  have f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f7L:(-1)*a<=0:=wlr an
  have f8L:(-1)*z<=0:=wpn zn
  have f9L:(8)*dq0+(-1)*g<=0:=by clear*-gd;omega
  have f10L:(-8)*dq0+g<=0:=by clear*-gd;omega
  have f11L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f12L:(-1)+a+(-2)*dq1<=0:=by clear*-;omega
  have f13L:(-1)+(-2)*dq2+n<=0:=by clear*-;omega
  have f14L:(-1)+dq0+(-2)*dq3<=0:=by clear*-gd;omega
  have f15L:(1)+(-1)*dq0<=0:=by clear*-ge gd;omega
  have f16L:u<=0:=by clear*-near;omega
  have f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0:=by clear*-near;omega
  have f18L:(-1)*D+(2)*dq2<=0:=by clear*-near;omega
  have f19L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f20L:(-1)*cr<=0:=wlx crn
  have f21L:(-1)*mark<=0:=wlE markn
  have f22L:(-1)*pure<=0:=wls puren
  have f23L:(-1)*out<=0:=wxX outn
  have f24L:(-1)*fer+(-1)*i<=0:=zg2 ferLo
  have f25L:(2)*dq4+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f26L:(-2)*dq4+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f27L:fer+(-1)*r<=0:=zgm ferHi
  have f28L:(-1)+M+(-2)*dq5+(-1)*w<=0:=by clear*-;omega
  have f29L:(-1)*ch+(2)*dq5+w<=0:=by clear*-contact2;omega
  have f31L:(1)+dq1<=0\/(-1)*dq1<=0:=by clear*-;omega
  have f32L:(1)+dq4<=0\/(-1)*dq4<=0:=by clear*-;omega
  have f33L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f35L:(1)+dq5<=0\/(-1)*dq5<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have cPaidL:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   clear*-cPaid
   split at cPaid<;>omega
  have badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq1+(224)*dq3+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0:=by
   clear*-ii bi bn vn iv
   omega
  have dq1LoL:(-1)*a+(2)*dq1<=0:=by
   clear * -
   unfold dq1
   omega
  have dq1RemL:(-1)*a+(2)*dq1<=0/\a+(-2)*dq1<=0\/(1)+(-1)*a+(2)*dq1<=0/\(-1)+a+(-2)*dq1<=0:=by
   clear * -
   unfold dq1
   omega
  have dq4HiL:(-1)+(-2)*dq4+fer<=0:=by
   clear * -
   unfold dq4
   omega
  have dq4RemL:(2)*dq4+(-1)*fer<=0/\(-2)*dq4+fer<=0\/(1)+(2)*dq4+(-1)*fer<=0/\(-1)+(-2)*dq4+fer<=0:=by
   clear * -
   unfold dq4
   omega
  exact @zYg i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f31L f32L f33L f35L gecaseL cPaidL badL iBitsL dq1LoL dq1RemL dq4HiL dq4RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide:(0:ℤ)<4) ge)] at bad
  have f26:0<=e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear*-limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear*-cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear*-ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43:(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/(0<=6+(-k)\/(0<=(-8)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=(-e)\/(0<=(-2)+e\/(0<=11+(-w)\/(0<=(-13)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=2+(-a)\/(0<=(-4)+a\/0<=(-1)+pure)))))))))))))))):=by clear*-pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44:(0<=6+(-k)\/(0<=(-8)+k\/(0<=5+(-r)\/(0<=(-7)+r\/(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-a)\/(0<=(-2)+a\/0<=(-1)+out)))))))))):=by clear*-ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear*-sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-2)+e\/(0<=(-e)\/(0<=1+(-2)*g+(-i)+r\/0<=(-1)+sy))))):=by clear*-sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase:0<g:=by omega
  have rnon:0<=r:=rn
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L:(-1)*i<=0:=woa ii
  have f1L:(-1)*b<=0:=woc bn
  have f2L:b+(-1)*i<=0:=wsX bi
  have f3L:(-1)*v<=0:=wn9 vn
  have f4L:(-1)+i+v<=0:=wmw iv
  have f5L:(-1)*e<=0:=znz en
  have f6L:(-1)+e<=0:=wnu eu
  have f7L:(2)*dq0+e+(-1)*r<=0:=by clear*-er;omega
  have f8L:(-2)*dq0+(-1)*e+r<=0:=by clear*-er;omega
  have f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0:=wly so
  have f10L:(-1)*a<=0:=wlr an
  have f11L:(-1)*z<=0:=wpn zn
  have f12L:(8)*dq1+(-1)*g<=0:=by clear*-gd;omega
  have f13L:(-8)*dq1+g<=0:=by clear*-gd;omega
  have f14L:k+(-1)*r+(-4)*u+w+z<=0:=by clear*-ord;omega
  have f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0:=by clear*-ord;omega
  have f16L:(-1)+(-1)*D<=0:=wpp lo
  have f17L:(-1)*D+(2)*dq2+(-1)*u<=0:=by clear*-lo;omega
  have f18L:(2)*dq2+(-1)*u<=0:=by clear*-;omega
  have f19L:(-1)+(-2)*dq2+u<=0:=by clear*-;omega
  have f20L:(-1)*a+(2)*dq3<=0:=by clear*-;omega
  have f21L:(-1)+a+(-2)*dq3<=0:=by clear*-;omega
  have f23L:(-1)+dq1+(-2)*dq4<=0:=by clear*-gd;omega
  have f24L:(8)+(-1)*g<=0:=by clear*-ge gd;omega
  have f25L:z<=0:=wxx zz
  have f26L:(-1)*e+v<=0:=by
   clear*-f26
   omega -splitDisjunctions
  have f27L:a+(2)*g+(-1)*r+(-1)*w<=0:=by clear*-high;omega
  have f28L:(-1)*a+(-2)*g+r+w<=0:=by clear*-high;omega
  have f29L:(-1)*i+(-2)*r+(4)*v+w<=0:=by clear*-high;omega
  have f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0:=by clear*-high;omega
  have f31L:v<=0\/(1)+(-1)*a<=0:=by clear*-high ii iv vn;omega
  have f32L:v<=0\/(-1)+a<=0:=by clear*-high ii iv vn;omega
  have f33L:(4)*dq5+(-1)*e+u<=0:=by clear*-;omega
  have f34L:(-3)+(-4)*dq5+e+(-1)*u<=0:=by clear*-;omega
  have f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0:=by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear*-side3;omega -splitDisjunctions))))
  have f36L:(-1)*M+(-1)*i<=0:=by clear*-mr;omega
  have f37L:(-1)*cr<=0:=wlx crn
  have f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0:=by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side8;omega -splitDisjunctions)))))))))
  have f39L:(-1)*mark<=0:=wlE markn
  have f40L:(-1)*pure<=0:=wls puren
  have f41L:(-1)*out<=0:=wxX outn
  have f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0:=by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side12;omega -splitDisjunctions)))))))))))))
  have f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0:=by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side10;omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side11;omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side12;omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side13;omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side14;omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side15;omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side16;omega -splitDisjunctions)))))))))))))))))
  have f44L:(-6)+k<=0\/(8)+(-1)*k<=0\/(-5)+r<=0\/(7)+(-1)*r<=0\/(1)+e<=0\/(1)+(-1)*e<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/a<=0\/(2)+(-1)*a<=0\/(1)+(-1)*out<=0:=by
   rcases f44 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side5;omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side6;omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side7;omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side8;omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side9;omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side10;omega -splitDisjunctions)))))))))))
  have f45L:(-1)*M+(-1)*a+(2)*fer+sy<=0:=wu6 fct
  have f46L:M+a+(-2)*fer+(-1)*sy<=0:=wvk fct
  have f47L:(2)*dq6+e+(-1)*fer<=0:=by clear*-ferPar;omega
  have f48L:(-2)*dq6+(-1)*e+fer<=0:=by clear*-ferPar;omega
  have f50L:(-1)*sy<=0:=wu2 syLo
  have f51L:(-1)+sy<=0:=wvf syHi
  have f52L:(-1)*fer+r<=0\/g<=0\/(1)+(-1)*e<=0\/(1)+e<=0\/(2)*g+(-1)*r<=0\/sy<=0:=by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f53L:(-1)*fer+r<=0\/g<=0\/(2)+(-1)*e<=0\/e<=0\/(-1)+(2)*g+i+(-1)*r<=0\/(1)+(-1)*sy<=0:=by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear*-side0;omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear*-side1;omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear*-side2;omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side3;omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear*-side4;omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear*-side5;omega -splitDisjunctions))))))
  have f54L:(2)*dq7+fer+(-1)*r<=0:=by clear*-;omega
  have f55L:(-1)+(-2)*dq7+(-1)*fer+r<=0:=by clear*-;omega
  have f56L:(-1)*dq7+(2)*dq8<=0:=by clear*-;omega
  have f57L:(-1)+dq7+(-2)*dq8<=0:=by clear*-;omega
  have f58L:(-1)+M+(-2)*dq9+(-1)*w<=0:=by clear*-;omega
  have f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w<=0\/(-1)*a+(-1)*ch+(-1)*e+(2)*r<=0:=by clear*-contact1;omega
  have f60L:(-1)*ch+(2)*dq9+w<=0:=by clear*-contact2;omega
  have f65L:(1)+dq3<=0\/(-1)*dq3<=0:=by clear*-;omega
  have f66L:dq2<=0\/(1)+(-1)*dq2<=0:=by clear*-;omega
  have f67L:(-2)+u<=0\/(3)+(-1)*u<=0:=by clear*-;omega
  have f68L:(-11)+w<=0\/(12)+(-1)*w<=0:=by clear*-;omega
  have f71L:(-1)+dq5+u<=0\/(2)+(-1)*dq5+(-1)*u<=0:=by clear*-;omega
  have f73L:(-1)+dq1<=0\/(2)+(-1)*dq1<=0:=by clear*-;omega
  have f74L:(-2)+a<=0\/(3)+(-1)*a<=0:=by clear*-;omega
  have f75L:i<=0\/(1)+(-1)*i<=0:=by clear*-;omega
  have f76L:dq4<=0\/(1)+(-1)*dq4<=0:=by clear*-;omega
  have f79L:(-5)+k<=0\/(6)+(-1)*k<=0:=by clear*-;omega
  have f81L:(-1)+dq8<=0\/(2)+(-1)*dq8<=0:=by clear*-;omega
  have f83L:(-6)+r<=0\/(7)+(-1)*r<=0:=by clear*-;omega
  have f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0:=by clear*-;omega
  have f86L:dq8<=0\/(1)+(-1)*dq8<=0:=by clear*-;omega
  have f88L:dq6<=0\/(1)+(-1)*dq6<=0:=by clear*-;omega
  have f89L:a<=0\/(1)+(-1)*a<=0:=by clear*-;omega
  have f90L:(-5)+r<=0\/(6)+(-1)*r<=0:=by clear*-;omega
  have f91L:b<=0\/(1)+(-1)*b<=0:=by clear*-;omega
  have f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0:=by clear*-;omega
  have f93L:(1)+dq6<=0\/(-1)*dq6<=0:=by clear*-;omega
  have f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0:=by clear*-;omega
  have f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0:=by clear*-;omega
  have f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0:=by clear*-;omega
  have f97L:(-16)+r<=0\/(17)+(-1)*r<=0:=by clear*-;omega
  have f101L:(-8)+dq0<=0\/(9)+(-1)*dq0<=0:=by clear*-;omega
  have f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0:=by clear*-;omega
  have f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0:=by clear*-;omega
  have gecaseL:(1)+(-1)*g<=0:=by
   clear*-gecase
   omega -splitDisjunctions
  have rnonL:(-1)*r<=0:=by
   clear*-rnon
   omega -splitDisjunctions
  have badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq4+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w<=0:=by
   clear*-bad
   omega -splitDisjunctions
  have vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0:=by
   clear*-ii bi bn vn iv
   omega
  have syBitsL:sy<=0/\(-1)*sy<=0\/(-1)+sy<=0/\(1)+(-1)*sy<=0:=by
   clear*-syLo syHi
   omega
  have dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0:=by
   clear * -
   unfold dq2
   omega
  have dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0:=by
   clear * -
   unfold dq3
   omega
  have dq6LoL:(2)*dq6+(-1)*fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6HiL:(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0:=by
   clear * -
   unfold dq6
   omega
  have dq7RemL:(2)*dq7+fer+(-1)*r<=0/\(-2)*dq7+(-1)*fer+r<=0\/(1)+(2)*dq7+fer+(-1)*r<=0/\(-1)+(-2)*dq7+(-1)*fer+r<=0:=by
   clear * -
   unfold dq7
   omega
  have dq8RemL:(-1)*dq7+(2)*dq8<=0/\dq7+(-2)*dq8<=0\/(1)+(-1)*dq7+(2)*dq8<=0/\(-1)+dq7+(-2)*dq8<=0:=by
   clear * -
   unfold dq8
   omega
  exact @zZj i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f33L f34L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f46L f47L f48L f50L f51L f52L f53L f54L f55L f56L f57L f58L f59L f60L f65L f66L f67L f68L f71L f73L f74L f75L f76L f79L f81L f83L f84L f86L f88L f89L f90L f91L f92L f93L f94L f95L f96L f97L f101L f102L f103L gecaseL rnonL badL vBitsL syBitsL dq2RemL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8RemL
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
