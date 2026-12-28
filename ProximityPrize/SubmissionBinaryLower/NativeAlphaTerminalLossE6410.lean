import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
def TerminalSiteKind.u4o:TerminalSiteKind->ℤ
 | .three=> -13
 | .one=> 28
 | .zero=> 30
 | _=> 0
private theorem a7
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:0<=h) (ho:0<=o) (hg:0<=g) (hg1_0:0<=g1)
  (aG:0<=yd) (aI:0<=zd) (hP:0<=P) (aH:0<=wp) (hm:0<=m) (aT:m<=2*th)
  (aX:yy=0\/yy=1) (aL:a+h=2*o+yy) (al:o=2*e2+zz) (aA:th=o+2*g)
  (aV:2*ep-m=0\/2*ep-m=1) (av:2*ep<=k)
  (hsc:(2*m<=th/\loss<=0)\/(th<=2*m/\loss<=2*m-th))
  (aW:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (aK:g-R-pb<=P)
  (aU:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (aJ:P=e2+2*wp)
  (aO:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aw:fw=wp+(R-g1)) (aQ:k=2*kr)
  (ap:loss = -(o+2*fw)) (am:x=e2+wp) (aR:Vv=kr-2*x)
  (aP:sc=k+R-g1)
  (chg H az:ℤ) (hH:16<=H) (aq:0<=chg) (aC:g1-H<=chg)
  (aN:4*az=zd+4*x+3*Vv-sc-zz)
  (aF:(g1=0/\zz=0)\/(g1=0/\zz=1)\/(g1=H/\zd=0/\zz=0)\/(2*H<=g1/\zd=0/\zz=0))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[hgoal]
 have aS:0<=yy:=by rcases aX with h|h<;>omega
 have aD:yy<=1:=by rcases aX with h|h<;>omega
 have ao:0<=2*ep-m:=by rcases aV with h|h<;>omega
 have aM:2*ep-m<=1:=by rcases aV with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aW with ⟨hp,hpl⟩|hp
  ·rcases aU with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,hm,ho,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ak,ao,hg,hg1,hm,aK,hpb2,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aH,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hm,aK,hpb2,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hpb1,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hpb1,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hm,aK,hpb2,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hpb1,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hpb1,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,hm,ho,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ak,ao,hg,ap,hm,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aH,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ao,hg,ap,hm,ho,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ak,ao,hg,ap,hm,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
   ·have aB:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ak,ao,hg,ap,hm,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ao,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,hg1,ap,hm,ho,aw,hsc2,al,aG,hzz]
  ·rcases aU with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,hm,ho,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ak,ao,hg,hg1,hm,aK,hpb2,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hm,aK,hpb2,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hm,aK,hpb2,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hsc1,al,aA,aG,aD,hzd0,hzz]
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,hm,ho,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ak,ao,hg,ap,hm,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,ap,hm,ho,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
   ·have aB:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ak,ao,hg,ap,hm,aw,hsc2,al,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,av,ao,hg1,ap,hm,hp,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,aL,hg1,hh,hm,ho,hp,hpb2,aB,al,aH,aD,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ao,hh,ap,hm,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ak,ao,ap,hm,aw,hsc2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hsc1,al,aA,aG,aD,hzd0,hzz]
 ·rcases aW with ⟨hp,hpl⟩|hp
  ·rcases aU with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,ho,hp,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,ap,ho,hp,aw,hsc2,al,aH,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,ap,ho,hp,aw,hsc2,al,aH,aA,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,hg,ap,ho,hp,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hpl,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hpl,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,hg,ap,ho,hp,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hpl,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aC,hcr1,hcr2,av,aM,aL,hg1,hp,hpb1,hpl,al,aA,aG,aD,hzd0,hzz]
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hg,ap,ho,hp,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ak,ao,hg,hg1,hh,aK,hpb2,hsc1,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,ap,ho,hp,aw,hsc2,al,aH,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,ap,ho,hp,aw,hsc2,al,aH,aA,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,hg,ap,ho,hp,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hh,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,hg,ap,ho,hp,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,hh,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
   ·have aB:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,av,ao,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,av,ao,hg1,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,av,ao,aL,hg1,hh,ap,ho,hpb2,aB,aw,hpl,hsc2,al,aH,aD,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ao,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,av,ao,hh,ap,hp,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hpl,hsc1,al,aA,aG,aD,hzd0,hzz]
  ·rcases aU with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ao,hg1,ap,aT,aK,hpb2,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,hH,aP,aR,ha,aq,hcr1,aQ,av,ao,hg1,ap,hp,aw,aN,hrg,hsc2,al,aA,aI,hzz]
      ·
       linarith only[am,hH,aP,aR,ha,aJ,aq,hcr1,aQ,hg1,ap,aK,hp,hpb2,aw,aN,hrg,hsc2,al,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aJ,aC,hcr1,av,ao,hg1,ap,aK,hp,hpb2,aw,hsc2,al,aA,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ao,hg1,ap,aT,aK,ho,hpb2,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aq,hcr1,hcr2,av,ao,aL,hg1,aK,ho,hp,hpb1,hpb2,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aC,hcr1,hcr2,av,ao,aL,hg1,aK,ho,hp,hpb1,hpb2,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ao,hg,hg1,hm,aK,ho,hpb2,al,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg,hg1,aK,hpb2,hsc1,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aq,hcr1,hcr2,av,ao,aL,hg1,aK,ho,hp,hpb1,hpb2,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aC,hcr1,hcr2,av,ao,aL,hg1,aK,ho,hp,hpb1,hpb2,al,aA,aG,aD,hzd0,hzz]
   ·rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ao,hg,hg1,hh,hm,aK,ho,hpb2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,aL,hg,hg1,hh,ap,aK,hp,hpb2,aw,hsc2,al,aA,aS,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,hH,aP,aR,ha,aq,hcr1,aQ,av,ao,hg1,ap,hp,aw,aN,hrg,hsc2,al,aA,aI,hzz]
      ·
       linarith only[am,hH,aP,aR,ha,aJ,aq,hcr1,aQ,ao,hg1,hh,ap,aK,hp,hpb2,aw,aN,hrg,hsc2,al,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aJ,aC,hcr1,av,ao,hg1,hh,ap,aK,hp,hpb2,aw,hsc2,al,aA,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ao,hg1,hh,hm,aK,ho,hpb2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,aL,hg,hg1,hh,ap,aK,hp,hpb2,aw,hsc2,al,aA,aS,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aq,hcr1,hcr2,av,ao,aL,hg1,hh,aK,ho,hp,hpb2,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aC,hcr1,hcr2,av,ao,aL,hg1,hh,aK,ho,hp,hpb2,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ao,hg1,hh,hm,aK,ho,hpb2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,aL,hg,hg1,hh,ap,aK,hp,hpb2,aw,hsc2,al,aA,aS,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aq,hcr1,hcr2,av,ao,aL,hg1,hh,aK,ho,hp,hpb2,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aC,hcr1,hcr2,av,ao,aL,hg1,hh,aK,ho,hp,hpb2,al,aA,aG,aD,hzd0,hzz]
   ·have aB:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aO with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr1,av,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,aP,aR,ha,aq,hcr1,aQ,av,ao,hg1,hh,ap,hp,hpb2,aB,aw,aN,hrg,hsc2,al,aA,aI,hzz]
      ·
       linarith only[am,hH,aP,aR,aJ,aq,hcr1,aQ,ao,hg1,hh,ap,aK,hpb2,aB,aw,aN,hrg,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aJ,aC,hcr1,av,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ao,hg1,hh,ap,aK,ho,hpb2,aB,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,av,ak,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aH,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hpb2,aB,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hpb2,aB,al,aA,aG,aD,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr2,av,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aJ,aq,hcr2,av,ao,hg1,hh,ap,aK,hpb2,aB,aw,hsc2,al,aA,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hpb2,aB,al,aA,aG,aD,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,hcr1,hcr2,av,ao,aL,hg1,hh,ho,hp,hpb2,aB,al,aA,aG,aD,hzd0,hzz]
private theorem a8
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:a=0) (hh:0<=h) (ho:0<=o) (hg:0<=g) (aY:0<=g1)
  (aH:0<=yd) (aK:0<=zd) (hP:0<=P) (aN:0<=wp) (hm:0<=m) (aT:m<=2*th)
  (aQ:yy=0\/yy=1) (aJ:a+h=2*o+yy) (al:o=2*e2+zz) (aq:th=o+2*g)
  (aL:2*ep-m=0\/2*ep-m=1) (aA:2*ep<=k)
  (hsc:(2*m<=th/\loss<=0)\/(th<=2*m/\loss<=2*m-th))
  (aZ:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (aW:g-R-pb<=P)
  (aX:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (aV:P=e2+2*wp)
  (aU:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aD:fw=wp+(R-g1)) (aR:k=2*kr)
  (aB:loss = -(o+2*fw)) (am:x=e2+wp) (aS:Vv=kr-2*x)
  (aC:sc=k+R-g1)
  (aG:0<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (ap:0<=chg) (av:g1-H<=chg)
  (aM:4*az=zd+4*x+3*Vv-sc-zz)
  (aF:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[hgoal]
 have aI:0<=yy:=by rcases aQ with h|h<;>omega
 have aO:yy<=1:=by rcases aQ with h|h<;>omega
 have ao:0<=2*ep-m:=by rcases aL with h|h<;>omega
 have aP:2*ep-m<=1:=by rcases aL with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aZ with ⟨hp,hpl⟩|hp
  ·rcases aX with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ao,hg,hg1,hm,ho,hpl,aG,al,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ak,aB,aD,aG,hsc2,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,ak,hg1,aB,aD,aG,hsc2,al,aN,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg1,hm,ho,hpl,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hpb1,hpl,hsc1,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hpb1,hpl,hsc1,al,aq,aH,aO,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg1,hm,ho,hpl,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hpb1,hpl,hsc1,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hpb1,hpl,hsc1,al,aq,aH,aO,hzd0,hzz]
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,hg,hg1,hm,ho,hpl,al,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ak,ao,aJ,aB,hm,hpb1,aD,aG,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,ak,ao,aJ,hg1,aB,hm,hpb1,aD,aG,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,hg1,hm,ho,hpl,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,ak,ao,hg1,hm,hpl,aG,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,ak,ao,hg1,hm,hpl,aG,aH,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aA,ao,hg,hg1,hm,ho,hpl,al,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,hcr2,ak,ao,hg1,hm,hpl,aG,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,hcr2,ak,ao,hg1,hm,hpl,aG,aH,hzz]
   ·have aw:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ao,aJ,hg1,hm,ho,hpb2,aw,hpl,aG,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ak,ao,aJ,aB,hm,hpb2,aw,aD,aG,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,ak,ao,aJ,hg1,aB,hm,hpb2,aw,aD,aG,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,hg1,hm,ho,hpl,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,ak,ao,hg1,hm,hpl,aG,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,ak,ao,hg1,hm,hpl,aG,aH,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aA,ao,aJ,hg1,hm,ho,hpb2,aw,hpl,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,hcr2,ak,ao,hg1,hm,hpl,aG,aH,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,hcr2,ak,ao,hg1,hm,hpl,aG,aH,hzz]
  ·rcases aX with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,hg,hg1,ho,hp,aG,hsc1,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hg,hg1,ho,hp,aG,hsc1,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hsc1,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hsc1,al,aq,aH,aO,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hg,hg1,ho,hp,aG,hsc1,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hsc1,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hsc1,al,aq,aH,aO,hzd0,hzz]
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,aY,aB,hm,hp,aD,hsc2,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aA,ao,aB,hm,ho,aD,hsc2,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aA,ao,aB,hm,ho,aD,hsc2,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
   ·have aw:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,aJ,hg1,hm,ho,hp,hpb2,aw,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,ap,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aC,ha,av,hcr1,hg1,aB,hm,hp,aD,aG,hsc2,al,aq,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,aJ,hg1,hm,ho,hp,hpb2,aw,al,aN,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aA,ao,aJ,hg1,hm,ho,hp,hpb2,aw,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hp,hsc1,al,aq,aH,hzd0,hzz]
 ·rcases aZ with ⟨hp,hpl⟩|hp
  ·rcases aX with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ao,hg,hg1,hm,ho,hpl,aG,al,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aA,ak,ao,aB,hp,aD,hsc2,al,aN,aq,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,av,hcr1,aA,ak,ao,hg1,aB,hp,aD,hsc2,al,aN,aq,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg1,hm,ho,hpl,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hpl,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hpl,al,aq,aH,aO,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg1,hm,ho,hpl,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hpl,al,aq,aH,aO,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,aP,aJ,hg1,hp,hpb1,hpl,al,aq,aH,aO,hzd0,hzz]
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,ao,hg,hg1,aB,ho,aD,hpl,aG,hsc2,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ak,ao,aJ,aB,hp,hpb1,aD,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,aA,ak,ao,aJ,hg1,aB,hp,hpb1,aD,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg,hg1,aB,ho,aD,hpl,aG,hsc2,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,ao,hg,hg1,aB,ho,aD,hpl,aG,hsc2,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
   ·have aw:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,aJ,hg1,ho,hpb2,aw,hpl,hsc1,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ak,ao,aJ,aB,hp,hpb2,aw,aD,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,aA,ak,ao,aJ,hg1,aB,hp,hpb2,aw,aD,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,aJ,hg1,ho,hpb2,aw,hpl,hsc1,al,aN,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aA,ao,aJ,hg1,ho,hpb2,aw,hpl,hsc1,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,hg1,hpl,hsc1,al,aq,aH,hzd0,hzz]
  ·rcases aX with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,hcr1,hg,hg1,aT,ho,hp,aG,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       rcases aQ with aQ|aQ
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,hH,aC,aS,ha,ap,hcr1,aR,aA,aL,hg1,aB,hp,aD,aM,hrg,hsc2,al,aq,aK,hzz]
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,hH,aC,aS,ha,ap,hcr1,aR,aA,aL,hg1,aB,hp,aD,aM,hrg,hsc2,al,aq,aK,hzz]
      ·
       linarith only[am,hH,aC,aS,ha,aV,ap,hcr1,aR,hg1,aB,aW,hp,hpb2,aD,aM,hrg,hsc2,al,aq,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aV,av,hcr1,aA,ao,hg1,aB,aW,hp,hpb2,aD,hsc2,al,aq,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,aA,ao,hg1,aT,ho,hp,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aV,ap,hcr1,hcr2,aA,ak,ao,hg1,aW,hp,hpb2,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aV,av,hcr1,hcr2,aA,ak,ao,hg1,aW,hp,hpb2,al,aq,aH,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aC,ha,ap,aA,ao,hg1,aT,ho,hp,aG,al,aN,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aV,ap,hcr1,hcr2,aA,ak,ao,hg1,aW,hp,hpb2,al,aq,aH,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aV,av,hcr1,hcr2,aA,ak,ao,hg1,aW,hp,hpb2,al,aq,aH,hzd0,hzz]
   ·rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,hg,hg1,aT,ho,hp,al,aq,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       rcases aQ with aQ|aQ
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,aC,aS,ha,ap,hcr1,aR,aA,ak,aL,aJ,hg1,aB,hp,hpb1,aD,aM,hrg,hsc2,al,aq,aQ,aK,hzz]
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,aC,aS,ha,ap,hcr1,aR,aA,ak,aL,aJ,hg1,aB,hp,hpb1,aD,aM,hrg,hsc2,al,aq,aQ,aK,hzz]
      ·
       linarith only[am,hH,aC,aS,ha,ap,hcr1,aR,ak,ao,aJ,hg1,aB,hp,hpb1,aD,aM,hrg,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,aA,ak,ao,aJ,hg1,aB,hp,hpb1,aD,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,hg,hg1,aT,ho,hp,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb1,al,aq,aH,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb1,al,aq,aH,aI,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,hg,hg1,aT,ho,hp,al,aN,aq,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb1,al,aq,aH,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb1,al,aq,aH,aI,hzd0,hzz]
   ·have aw:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aU with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aA,ao,aJ,hg1,ho,hp,hpb2,aw,hsc1,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       rcases aQ with aQ|aQ
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,aC,aS,ha,ap,hcr1,aR,aA,ak,aL,aJ,hg1,aB,hp,hpb2,aw,aD,aM,hrg,hsc2,al,aq,aQ,aK,hzz]
       ·rcases aL with aL|aL
        ·
         exfalso;clear * - ha aL hp al aq hzz;omega
        ·
         linarith only[am,aC,aS,ha,ap,hcr1,aR,aA,ak,aL,aJ,hg1,aB,hp,hpb2,aw,aD,aM,hrg,hsc2,al,aq,aQ,aK,hzz]
      ·
       linarith only[am,hH,aC,aS,ha,ap,hcr1,aR,ak,ao,aJ,hg1,aB,hp,hpb2,aw,aD,aM,hrg,hsc2,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,aA,ak,ao,aJ,hg1,aB,hp,hpb2,aw,aD,hsc2,al,aq,aI,aK,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aA,ao,aJ,hg1,ho,hp,hpb2,aw,hsc1,al,aN,aI,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb2,aw,al,aq,aH,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb2,aw,al,aq,aH,aI,hzd0,hzz]
    ·
     rcases aF with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aA,ao,aJ,hg1,ho,hp,hpb2,aw,hsc1,al,aq,aI,aK,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb2,aw,al,aq,aH,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,av,hcr1,hcr2,aA,ak,ao,aJ,hg1,hp,hpb2,aw,al,aq,aH,aI,hzd0,hzz]
private theorem a9
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:1<=a) (hh:0<=h) (ho:0<=o) (hg:0<=g) (aT:0<=g1)
  (aI:0<=yd) (aL:0<=zd) (hP:0<=P) (aQ:0<=wp) (hm:0<=m) (aW:m<=2*th)
  (aU:yy=0\/yy=1) (aD:a+h=2*o+yy) (al:o=2*e2+zz) (aA:th=o+2*g)
  (aR:2*ep-m=0\/2*ep-m=1) (aw:2*ep<=k)
  (hsc:(2*m<=th/\loss<=0)\/(th<=2*m/\loss<=2*m-th))
  (aZ:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (aN:g-R-pb<=P)
  (aY:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (aM:P=e2+2*wp)
  (aV:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aq:fw=wp+(R-g1)) (aO:k=2*kr)
  (ao:loss = -(o+2*fw)) (am:x=e2+wp) (aP:Vv=kr-2*x)
  (aF:sc=k+R-g1)
  (aK:0<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (ap:0<=chg) (aB:g1-H<=chg)
  (aJ:4*az=zd+4*x+3*Vv-sc-zz)
  (aH:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[hgoal]
 have aX:0<=yy:=by rcases aU with h|h<;>omega
 have aC:yy<=1:=by rcases aU with h|h<;>omega
 have av:0<=2*ep-m:=by rcases aR with h|h<;>omega
 have aS:2*ep-m<=1:=by rcases aR with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aZ with ⟨hp,hpl⟩|hp
  ·rcases aY with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aw,av,aD,hg,hh,ao,hm,aq,hsc2,al,aC,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,ak,av,ao,hm,aq,hsc2,al,aQ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aw,ak,av,hg1,ao,hm,aq,hsc2,al,aQ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hh,ao,hm,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hpb1,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hpb1,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hh,ao,hm,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hpb1,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hpb1,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,av,hg,ao,hm,ho,aq,hsc2,al,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,ak,av,ao,hm,aq,hsc2,al,aQ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aw,ak,av,hg1,ao,hm,aq,hsc2,al,aQ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,av,ao,hm,ho,aq,hsc2,al,aQ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ap,hcr1,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,aB,hcr1,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aw,av,hg,ao,hm,ho,aq,hsc2,al,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ap,hcr1,hcr2,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,aB,hcr1,hcr2,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
   ·have aG:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,av,hh,ao,hm,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,ak,av,ao,hm,aq,hsc2,al,aQ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aw,ak,av,hg1,ao,hm,aq,hsc2,al,aQ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,av,ao,hm,ho,aq,hsc2,al,aQ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ap,hcr1,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,aB,hcr1,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aw,av,hh,ao,hm,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ap,hcr1,hcr2,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,aB,hcr1,hcr2,ak,aD,hg1,hh,ao,aq,aK,hsc2,al,aI,aC,hzz]
  ·rcases aY with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,ap,hcr1,aT,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,ap,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,aB,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,aM,ap,aw,av,ao,hm,aN,hp,hpb2,aq,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr2,aw,av,aT,ao,hm,hp,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hsc1,al,aA,aI,aC,hzd0,hzz]
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,ap,hcr1,aT,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,ap,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,aB,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hh,ao,hm,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,ap,hcr2,aT,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
   ·have aG:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ap,hcr1,av,aT,hh,ao,hm,hp,hpb2,aG,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,ap,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aF,ha,aB,hcr1,hg1,ao,hm,hp,aq,aK,hsc2,al,aA,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hg1,hh,hm,hp,hpb2,aG,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ap,hcr2,av,aT,hh,ao,hm,hp,hpb2,aG,aq,aK,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hp,hsc1,al,aA,aI,aC,hzd0,hzz]
 ·rcases aZ with ⟨hp,hpl⟩|hp
  ·rcases aY with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,hcr1,aw,av,aD,hg,hh,ao,hp,aq,hsc2,al,aA,aC,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,ak,av,ao,hp,aq,hsc2,al,aQ,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,aw,ak,av,hg1,ao,hp,aq,hsc2,al,aQ,aA,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hh,ao,aW,hp,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hpl,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hpl,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hh,ao,aW,hp,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hpl,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aw,aS,aD,hg1,hp,hpb1,hpl,al,aA,aI,aC,hzd0,hzz]
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,av,hg,ao,ho,hp,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,ak,av,ao,hp,aq,hsc2,al,aQ,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,aw,ak,av,hg1,ao,hp,aq,hsc2,al,aQ,aA,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,av,hg,ao,ho,hp,aq,hsc2,al,aQ,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,av,hg,ao,ho,hp,aq,hsc2,al,aQ,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
   ·have aG:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,av,hh,ao,hp,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aw,av,hh,ao,hp,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,aw,av,hg1,hh,ao,hp,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,aw,av,aD,hg1,hh,ao,ho,hpb2,aG,aq,hpl,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aw,av,hh,ao,hp,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,hpl,hsc1,al,aA,aI,aC,hzd0,hzz]
  ·rcases aY with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,hg1,ao,aW,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       rcases aU with aU|aU
       ·rcases aR with aR|aR
        ·
         by_cases hb0:e2<=0
         ·
          exfalso;linarith only[am,hH,aF,aP,ha,hb0,hcr1,aO,aw,aR,aD,hg1,ao,hp,hpb1,aq,aJ,hrg,hsc2,al,aA,aU,hzd0,hzz]
         ·have hb0':1<=e2:=by omega
          by_cases hb1:Vv<=(-1)
          ·
           linarith only[am,aF,aP,ha,hb1,ap,hcr1,aO,aw,aR,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
          ·have hb1':0<=Vv:=by omega
           linarith only[am,hH,aF,aP,ha,hb1',ap,hcr1,aO,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
        ·
         linarith only[am,hH,aF,aP,ha,ap,hcr1,aO,aw,aR,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
       ·rcases aR with aR|aR
        ·
         by_cases hb0:Vv<=(-1)
         ·
          linarith only[am,aF,aP,ha,hb0,ap,hcr1,aO,aw,aR,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
         ·have hb0':0<=Vv:=by omega
          linarith only[am,hH,aF,aP,ha,hb0',ap,hcr1,aO,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
        ·
         linarith only[am,hH,aF,aP,ha,ap,hcr1,aO,aw,aR,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
      ·
       linarith only[am,hH,aF,aP,ha,aM,ap,hcr1,aO,hg1,ao,aN,hp,hpb2,aq,aJ,hrg,hsc2,al,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aB,hcr1,aw,av,hg1,ao,aN,hp,hpb2,aq,hsc2,al,aA,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,hg1,ao,aW,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,aN,hp,hpb1,hpb2,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,aN,hp,hpb1,hpb2,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,hg1,ao,aW,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,aN,hp,hpb1,hpb2,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,aN,hp,hpb1,hpb2,aA,aI,aC,hzd0,hzz]
   ·rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,aw,av,hg1,hh,ao,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       rcases aU with aU|aU
       ·rcases aR with aR|aR
        ·
         by_cases hb0:pb<=0
         ·
          by_cases hb1:e2<=0
          ·
           exfalso;linarith only[am,hH,aF,aP,ha,hb0,hb1,hcr1,aO,aw,aR,aD,hg1,ao,hp,hpb2,aq,aJ,hrg,hsc2,al,aA,aU,hzd0,hzz]
          ·have hb1':1<=e2:=by omega
           linarith only[am,aF,aP,ha,hb1',ap,hcr1,aO,aw,aR,aD,hg1,ao,hp,hpb1,aq,aJ,hrg,hsc2,al,aA,aU,aL,hzz]
         ·have hb0':1<=pb:=by omega
          linarith only[am,aF,aP,ha,hb0',ap,hcr1,aO,aw,ak,aR,aD,hg1,ao,hp,hpb2,aq,aJ,hrg,hsc2,al,aA,aU,aL,hzz]
        ·
         linarith only[am,hH,aF,aP,ha,ap,hcr1,aO,aw,aR,hg1,ao,hp,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
       ·
        linarith only[am,aF,aP,ha,ap,hcr1,aO,aw,ak,av,aD,hg1,ao,hp,hpb1,aq,aJ,hrg,hsc2,al,aA,aU,aL,hzz]
      ·
       linarith only[am,hH,aF,aP,aM,ap,hcr1,aO,ak,av,aD,hg1,hh,ao,aN,hp,hpb2,aq,aJ,hrg,hsc2,al,aA,aX,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,aw,ak,av,aD,hg1,hh,ao,aN,hp,hpb2,aq,hsc2,al,aA,aX,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,aw,av,hg1,hh,ao,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aF,ha,aM,ap,aw,av,hg1,hh,ao,aN,hp,hpb2,aq,aK,hsc2,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
   ·have aG:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aV with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr1,aw,av,hg1,hh,ao,aN,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,aF,aP,ha,ap,hcr1,aO,aw,ak,av,aD,hg1,ao,hp,hpb2,aG,aq,aJ,hrg,hsc2,al,aA,aX,aL,hzz]
      ·
       linarith only[am,hH,aF,aP,aM,ap,hcr1,aO,av,hg1,hh,ao,aN,hpb2,aG,aq,aJ,hrg,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,aw,av,hg1,hh,ao,aN,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ha,ap,aw,av,aD,hg1,hh,ao,hp,hpb2,aG,aq,hsc2,al,aQ,aC,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr2,aw,av,hg1,hh,ao,aN,hpb2,aG,aq,hsc2,al,aA,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,ap,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aB,hcr1,hcr2,aw,ak,av,aD,hg1,hh,aN,hp,hpb2,al,aA,aI,aC,hzd0,hzz]
private theorem ab
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:a=1) (hh:2<=h) (ho:0<=o) (hg:0<=g) (hg1_0:0<=g1)
  (aI:0<=yd) (aJ:0<=zd) (hP:0<=P) (aL:0<=wp) (hm:0<=m) (hmcap:m<=2*th)
  (aX:yy=0\/yy=1) (aF:a+h=2*o+yy) (al:o=2*e2+zz) (aA:th=o+2*g)
  (aU:2*ep-m=0\/2*ep-m=1) (aK:2*ep<=k)
  (hsc:(2*m<=th/\loss<=0)\/(th<=2*m/\loss<=2*m-th))
  (aV:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (aP:g-R-pb<=P)
  (aT:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (aO:P=e2+2*wp)
  (aQ:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aG:fw=wp+(R-g1)) (aR:k=2*kr)
  (aD:loss = -(o+2*fw)) (am:x=e2+wp) (aS:Vv=kr-2*x)
  (aq:sc=k+R-g1)
  (av:18<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (ao:0<=chg) (aB:g1-H<=chg)
  (aN:4*az=zd+4*x+3*Vv-sc-zz)
  (aH:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(-13):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<= -13 by linarith only[hgoal]
 have hyy0:0<=yy:=by rcases aX with h|h<;>omega
 have aw:yy<=1:=by rcases aX with h|h<;>omega
 have ap:0<=2*ep-m:=by rcases aU with h|h<;>omega
 have aM:2*ep-m<=1:=by rcases aU with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aV with ⟨hp,hpl⟩|hp
  ·rcases aT with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,aF,hg,hg1,hh,hm,hpl,av,al,aw,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ak,aD,aG,av,hsc2,al,aL,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,ak,hg1,aD,aG,av,hsc2,al,aL,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ap,aF,hg1,hh,hm,hpl,av,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hpb1,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hpb1,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ap,aF,hg1,hh,hm,hpl,av,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hpb1,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hpb1,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hm,hpb1,hpl,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hh,aD,hm,hpb1,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hm,hpb1,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,aF,hg1,hh,hm,aP,hpb2,av,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hm,hpb1,hpl,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,hcr2,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,hcr2,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hm,hpb2,aC,hpl,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hh,aD,hm,hpb2,aC,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hm,hpb2,aC,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,aF,hh,aD,aG,av,hsc2,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hm,hpb2,aC,hpl,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,hcr2,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,hcr2,aF,hg1,hh,aD,aG,av,hsc2,al,aI,aw,hzz]
  ·rcases aT with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,aF,hg,hg1,hh,hp,av,hsc1,al,aA,aw,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,aF,hg,hg1,hh,hp,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,aF,hg,hg1,hh,hp,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hsc1,al,aA,aI,aw,hzd0,hzz]
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hm,hp,hpb1,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,aF,hg1,hh,aP,hp,hpb1,hpb2,av,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hm,hp,hpb1,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hm,hp,hpb2,aC,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,ao,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,hg1,aD,hm,hp,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ap,aF,hg1,hh,hp,hpb2,aC,av,hsc1,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hm,hp,hpb2,aC,av,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hsc1,al,aA,aI,aw,hzd0,hzz]
 ·rcases aV with ⟨hp,hpl⟩|hp
  ·rcases aT with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,aF,hg,hg1,hh,hpl,av,hsc1,al,aA,aw,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      have aW:(3:ℤ)*(11*(g1-R)-(3*k+30*x+6*zz+3*chg))<=(3:ℤ)*(-13)+1:=by linarith only[am,aq,ha,ao,hcr1,ak,ap,aD,hp,aG,av,hsc2,al,aL,aA,aJ,hzz]
      clear * - aW;omega
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ak,ap,hg1,aD,hp,aG,av,hsc2,al,aL,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ap,aF,hg,hg1,hh,hpl,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hpl,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hpl,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,ap,aF,hg,hg1,hh,hpl,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hpl,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,aM,aF,hg1,hp,hpb1,hpl,al,aA,aI,aw,hzd0,hzz]
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hpb1,hpl,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hh,aD,hp,hpb1,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hp,hpb1,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,aF,hg1,hh,aP,hpb1,hpb2,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hpb1,hpl,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hpb2,aC,hpl,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hh,aD,hp,hpb2,aC,aG,av,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hp,hpb2,aC,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,aF,hg1,hh,aP,hpb2,aC,av,hsc1,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hpb2,aC,hpl,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hpl,hsc1,al,aA,aI,aw,hzd0,hzz]
  ·rcases aT with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,hcr1,aF,hg,hg1,hh,aP,hpb2,av,al,aw,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,hH,aq,aS,ha,ao,hcr1,aR,hg1,aD,hp,aG,aN,av,hrg,hsc2,al,aA,aJ,hzz]
      ·
       linarith only[am,hH,aq,aS,ha,aO,ao,hcr1,aR,hg1,aD,aP,hp,hpb2,aG,aN,hrg,hsc2,al,aA,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aO,aB,hcr1,hg1,aD,aP,hp,hpb2,aG,av,hsc2,al,aA,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,aF,hg,hg1,hh,aP,hpb2,av,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aO,ao,hcr1,hcr2,aK,ak,ap,hg1,aP,hp,hpb2,al,aA,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aO,aB,hcr1,hcr2,aK,ak,ap,hg1,aP,hp,hpb2,al,aA,aI,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,aF,hg,hg1,hh,aP,hpb2,av,al,aL,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aO,ao,hcr1,hcr2,aK,ak,ap,hg1,aP,hp,hpb2,al,aA,aI,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aO,aB,hcr1,hcr2,aK,ak,ap,hg1,aP,hp,hpb2,al,aA,aI,hzd0,hzz]
   ·rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hp,hpb1,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,hH,aq,aS,ha,ao,hcr1,aR,hg1,aD,hp,aG,aN,av,hrg,hsc2,al,aA,aJ,hzz]
      ·
       linarith only[am,hH,aq,aS,ha,ao,hcr1,aR,ap,hg1,hh,aD,hp,hpb1,aG,aN,hrg,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hp,hpb1,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,hg1,hh,aP,hp,hpb1,hpb2,av,hsc1,al,aA,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb1,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hp,hpb1,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb1,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb1,al,aA,aI,aw,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aQ with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr1,ap,hg1,hh,hp,hpb2,aC,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,aq,aS,ha,ao,hcr1,aR,ap,hg1,hh,aD,hp,hpb2,aC,aG,aN,av,hrg,hsc2,al,aA,aJ,hzz]
      ·
       linarith only[am,hH,aq,aS,ha,ao,hcr1,aR,ap,hg1,hh,aD,hp,hpb2,aC,aG,aN,hrg,hsc2,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,ha,aB,hcr1,ap,hg1,hh,aD,hp,hpb2,aC,aG,av,hsc2,al,aA,aJ,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,aO,ao,ap,aF,hg1,hh,aP,hp,hpb2,aC,av,al,aL,aA,aw,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb2,aC,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb2,aC,al,aA,aI,aw,hzd0,hzz]
    ·
     rcases aH with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,ha,ao,hcr2,ap,hg1,hh,hp,hpb2,aC,av,hsc1,al,aA,aJ,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ao,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb2,aC,al,aA,aI,aw,hzd0,hzz]
     ·have ak:0<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aB,hcr1,hcr2,aK,ap,aF,hg1,hh,hp,hpb2,aC,al,aA,aI,aw,hzd0,hzz]
private theorem ai
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:(-1)<=h) (ho:(-1)<=o) (hg:0<=g) (aQ:0<=g1)
  (aL:0<=yd) (aK:0<=zd) (hP:0<=P) (aY:0<=wp) (hm:0<=m) (aH:m<=2*th)
  (aZ:yy=0\/yy=1) (aG:a+h=2*o+yy) (al:o=2*e2+zz) (av:th=o+2*g)
  (aW:2*ep-m=0\/2*ep-m=1) (aJ:2*ep-2<=k)
  (hsc:(2*m<=th/\loss<=2)\/(th<=2*m/\loss<=2*m-th+2))
  (aX:(ep<=th-m/\ep-1<=a+2*R)\/th-m-1-a=2*R)
  (aN:g-1-R-pb<=P)
  (aV:(th-ep-h-1<=0/\pb=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=1))
  (aM:P=e2+2*wp)
  (aR:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aC:fw=wp+(R-g1)) (aS:k=2*kr)
  (ao:loss = -(o+2*fw)) (am:x=e2+wp) (aT:Vv=kr-2*x)
  (aB:sc=k+R-g1)
  (aD: -10<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (aq:0<=chg) (aA:g1-H<=chg)
  (aP:4*az=zd+4*x+3*Vv-sc-zz)
  (aI:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(28):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=28 by linarith only[hgoal]
 have hyy0:0<=yy:=by rcases aZ with h|h<;>omega
 have ap:yy<=1:=by rcases aZ with h|h<;>omega
 have aw:0<=2*ep-m:=by rcases aW with h|h<;>omega
 have aO:2*ep-m<=1:=by rcases aW with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aX with ⟨hp,hpl⟩|hp
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aG,hg,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr1,aG,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aB,ha,aM,aA,aG,hg1,hh,ao,aC,aD,hsc2,al,ap,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,hm,aH,aN,hpb2,hpl,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hpb1,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hpb1,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr2,aG,hg1,hh,hm,aH,aN,hpb2,aD,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hpb1,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hpb1,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aG,hg,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr1,aG,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aB,aM,aA,hcr1,aG,hg1,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,hm,aN,hpb2,hpl,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aq,hcr1,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aA,hcr1,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr2,aG,hh,ao,hm,aH,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aq,hcr1,hcr2,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aA,hcr1,hcr2,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
   ·have aF:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aw,aG,hg,hh,ao,hm,hpb2,aF,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,aJ,aw,hh,ao,hm,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,aJ,aw,hg1,hh,ao,hm,hpb2,aF,aC,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,ao,hm,aC,hpl,aD,hsc2,al,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aq,hcr1,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aA,hcr1,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,aJ,aw,hh,ao,hm,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aq,hcr1,hcr2,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,aA,hcr1,hcr2,aG,hg1,hh,ao,ho,aC,aD,hsc2,al,aL,ap,hzz]
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aQ,ao,hm,aH,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aq,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aA,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aG,hg1,hh,aH,aN,hp,hpb2,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr2,aQ,ao,hm,aH,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hsc1,al,av,aL,ap,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aQ,ao,hm,aH,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aq,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aA,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,aH,aN,hp,hpb2,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr2,aQ,ao,hm,aH,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
   ·have aF:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aw,aQ,hh,ao,hm,hp,hpb2,aF,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aq,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aA,hcr1,hg1,ao,hm,hp,aC,aD,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aJ,aw,aG,hg1,hh,hp,hpb2,aF,aD,al,aY,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr2,aw,aQ,hh,ao,hm,hp,hpb2,aF,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hsc1,al,av,aL,ap,hzd0,hzz]
 ·rcases aX with ⟨hp,hpl⟩|hp
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aw,aG,hg,hh,ao,aH,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr1,aw,aG,hh,ao,aH,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aB,aM,aA,hcr1,aw,aG,hg1,hh,ao,hm,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,hm,aH,aN,hpb2,hpl,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hpl,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hpl,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr2,aG,hg1,hh,hm,aH,aN,hpb2,aD,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hpl,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aO,aG,hg1,hp,hpb1,hpl,al,av,aL,ap,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aq,hcr1,aw,aG,hg,hh,ao,aH,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr1,aw,aG,hh,ao,aH,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aB,aM,aA,hcr1,aw,aG,hg1,hh,ao,aH,hp,aC,aD,hsc2,al,av,ap,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,hm,aN,hpb2,hpl,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,hcr2,aw,aG,hg1,hh,ao,aH,aN,hpb2,aC,aD,hsc2,al,av,ap,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
   ·have aF:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,aJ,aw,hh,ao,hp,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr1,aJ,aw,hh,ao,hp,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,aJ,aw,hg1,hh,ao,hp,hpb2,aF,aC,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,aq,aJ,aw,aG,hg1,hh,ao,hpb2,aF,aC,hpl,hsc1,hsc2,al,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aq,hcr2,aJ,aw,hh,ao,hp,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,ho,hpl,hsc1,al,av,aL,ap,hzd0,hzz]
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aM,aq,hcr1,hg1,ao,aH,aN,hp,hpb2,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       have aU:(10:ℤ)*(11*(g1-R)-(3*k+30*x+6*zz+3*chg))<=(10:ℤ)*(28)+3:=by linarith only[am,hH,aB,aT,ha,aq,hcr1,aS,hg1,ao,hp,aC,aP,aD,hrg,hsc2,al,av,aK,hzz]
       clear * - aU;omega
      ·
       linarith only[am,hH,aB,aT,ha,aM,aq,hcr1,aS,hg1,ao,aN,hp,hpb2,aC,aP,hrg,hsc2,al,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aM,aA,hcr1,hg1,ao,aN,hp,hpb2,aC,aD,hsc2,al,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aG,hg1,hh,aH,aN,hp,hpb2,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,aH,hp,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,aH,hp,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aM,aq,hcr2,hg1,hm,aH,aN,hp,hpb2,aD,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,aN,hp,hpb2,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,aN,hp,hpb2,al,av,aL,ap,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aM,aq,hcr1,aw,hg1,hh,ao,aH,aN,hp,hpb2,aC,aD,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       have aU:(10:ℤ)*(11*(g1-R)-(3*k+30*x+6*zz+3*chg))<=(10:ℤ)*(28)+3:=by linarith only[am,hH,aB,aT,ha,aq,hcr1,aS,hg1,ao,hp,aC,aP,aD,hrg,hsc2,al,av,aK,hzz]
       clear * - aU;omega
      ·
       linarith only[am,hH,aB,aT,aM,aq,hcr1,aS,aw,hg1,hh,ao,aN,hpb1,hpb2,aC,aP,hrg,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aB,ha,aM,aA,hcr1,aw,hg1,hh,ao,aN,hp,hpb2,aC,aD,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aB,aM,aq,aw,aG,hg1,hh,aH,aN,hp,hpb2,aD,al,av,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,aH,hp,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,aH,hp,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aB,aM,aq,hcr2,aw,hg1,hh,hm,aH,aN,hp,hpb2,aD,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,aN,hp,hpb2,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,aN,hp,hpb2,al,av,aL,ap,hzd0,hzz]
   ·have aF:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,aq,hcr1,aJ,aw,hg1,hh,ao,aN,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,aB,aT,ha,aq,hcr1,aS,aw,hg1,hh,ao,hp,hpb2,aF,aC,aP,aD,hrg,hsc2,al,av,aK,hzz]
      ·
       linarith only[am,hH,aB,aT,aM,aq,hcr1,aS,aw,hg1,hh,ao,aN,hpb2,aF,aC,aP,hrg,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aA,hcr1,aJ,aw,hg1,hh,ao,aN,hpb2,aF,aC,hsc2,al,av,aK,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,aq,aJ,aw,aG,hg1,hh,ao,hp,hpb2,aF,aC,hsc2,al,aY,ap,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hpb2,aF,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hpb2,aF,al,av,aL,ap,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,aq,hcr2,aJ,aw,hg1,hh,ao,aN,hpb2,aF,aC,hsc2,al,av,aK,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aq,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hpb2,aF,al,av,aL,ap,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aJ,aw,aG,hg1,hh,hp,hpb2,aF,al,av,aL,ap,hzd0,hzz]
private theorem aj
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:(-1)<=h) (ho:(-1)<=o) (hg:0<=g) (aQ:0<=g1)
  (aK:0<=yd) (aL:0<=zd) (hP:0<=P) (aY:0<=wp) (hm:0<=m) (aG:m<=2*th)
  (aZ:yy=0\/yy=1) (aF:a+h=2*o+yy) (al:o=2*e2+zz) (aw:th=o+2*g)
  (aW:2*ep-m=0\/2*ep-m=1) (aD:2*ep-2<=k)
  (hsc:(2*m<=th/\loss<=2)\/(th<=2*m/\loss<=2*m-th+2))
  (aX:(ep<=th-m/\ep-1<=a+2*R)\/th-m-1-a=2*R)
  (aN:g-1-R-pb<=P)
  (aV:(th-ep-h-1<=0/\pb=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=1))
  (aM:P=e2+2*wp)
  (aR:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (aB:fw=wp+(R-g1)) (aS:k=2*kr)
  (ao:loss = -(o+2*fw)) (am:x=e2+wp) (aT:Vv=kr-2*x)
  (aH:sc=k+R-g1)
  (aJ: -11<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (ap:0<=chg) (aA:g1-H<=chg)
  (aP:4*az=zd+4*x+3*Vv-sc-zz)
  (aI:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (hrg:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(30):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=30 by linarith only[hgoal]
 have hyy0:0<=yy:=by rcases aZ with h|h<;>omega
 have av:yy<=1:=by rcases aZ with h|h<;>omega
 have aq:0<=2*ep-m:=by rcases aW with h|h<;>omega
 have aO:2*ep-m<=1:=by rcases aW with h|h<;>omega
 rcases hsc with ⟨hsc1,hsc2⟩|⟨hsc1,hsc2⟩
 ·rcases aX with ⟨hp,hpl⟩|hp
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,ao,hm,aG,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aH,aM,ap,hcr1,aF,hh,ao,hm,aG,aB,aJ,hsc2,al,aw,av,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aH,ha,aM,aA,aF,hg1,hh,ao,aB,aJ,hsc2,al,av,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hpb2,hpl,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hpb1,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hpb1,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr2,aD,aq,hg1,hm,aG,aN,hpb2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hpb1,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hpb1,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,ao,hm,aG,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aH,aM,ap,hcr1,aF,hh,ao,hm,aG,aB,aJ,hsc2,al,aw,av,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aH,aM,aA,hcr1,aF,hg1,hh,ao,hm,aG,aB,aJ,hsc2,al,aw,av,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aN,hpb2,hpl,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ap,hcr1,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,aA,hcr1,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aD,aq,ao,hm,aG,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ap,hcr1,hcr2,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,aA,hcr1,hcr2,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,hh,ao,hm,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,hh,ao,hm,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,aD,aq,hg1,hh,ao,hm,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,ao,hm,aB,hpl,hsc2,al,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ap,hcr1,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,aA,hcr1,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aD,aq,hh,ao,hm,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ap,hcr1,hcr2,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,aA,hcr1,hcr2,aF,hg1,hh,ao,ho,aB,aJ,hsc2,al,aK,av,hzz]
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr1,aQ,ao,hm,aG,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,ap,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,aA,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hp,hpb2,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr2,aQ,ao,hm,aG,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hsc1,al,aw,aK,av,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr1,aQ,ao,hm,aG,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,ap,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,aA,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hp,hpb2,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr2,aQ,ao,hm,aG,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr1,aq,aQ,hh,ao,hm,hp,hpb2,aC,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,ap,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,aA,hcr1,hg1,ao,hm,hp,aB,aJ,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,hp,hpb2,aC,al,aY,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,ap,hcr2,aq,aQ,hh,ao,hm,hp,hpb2,aC,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hsc1,al,aw,aK,av,hzd0,hzz]
 ·rcases aX with ⟨hp,hpl⟩|hp
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,ao,aG,hp,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aH,aM,ap,hcr1,aq,aF,hh,ao,aG,hp,aB,aJ,hsc2,al,aw,av,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,hP,aH,aM,aA,hcr1,aq,aF,hg1,hh,ao,hm,hp,aB,aJ,hsc2,al,aw,av,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hpb2,hpl,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hpl,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hpl,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr2,aD,aq,hg1,hm,aG,aN,hpb2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hpl,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aO,aF,hg1,hp,hpb1,hpl,al,aw,aK,av,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,ao,aG,hp,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,ao,aG,hp,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,aD,aq,hg1,ao,aG,hp,aB,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aN,hpb2,hpl,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr2,aD,aq,hg1,hh,ao,aG,aN,hpb2,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,hh,ao,hp,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr1,aD,aq,hh,ao,hp,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,aD,aq,hg1,hh,ao,hp,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,ao,hpb2,aC,aB,hpl,hsc1,hsc2,al,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,ap,hcr2,aD,aq,hh,ao,hp,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,ho,hpl,hsc1,al,aw,aK,av,hzd0,hzz]
  ·rcases aV with ⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩|⟨hpb1,hpb2⟩
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,aM,ap,hcr1,hg1,ao,aG,aN,hp,hpb2,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       have aU:(5:ℤ)*(11*(g1-R)-(3*k+30*x+6*zz+3*chg))<=(5:ℤ)*(30)+1:=by linarith only[am,hH,aH,aT,ha,ap,hcr1,aS,hg1,ao,hp,aB,aP,aJ,hrg,hsc2,al,aw,aL,hzz]
       clear * - aU;omega
      ·
       linarith only[am,hH,aH,aT,ha,aM,ap,hcr1,aS,hg1,ao,aN,hp,hpb2,aB,aP,hrg,hsc2,al,aw,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aH,ha,aM,aA,hcr1,hg1,ao,aN,hp,hpb2,aB,aJ,hsc2,al,aw,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hp,hpb2,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,aG,hp,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,aG,hp,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,aM,ap,hcr2,hg1,hm,aG,aN,hp,hpb2,aJ,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,aN,hp,hpb2,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,aN,hp,hpb2,al,aw,aK,av,hzd0,hzz]
   ·rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,aM,ap,hcr1,aq,hg1,hh,ao,aG,aN,hp,hpb2,aB,aJ,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       have aU:(5:ℤ)*(11*(g1-R)-(3*k+30*x+6*zz+3*chg))<=(5:ℤ)*(30)+1:=by linarith only[am,hH,aH,aT,ha,ap,hcr1,aS,hg1,ao,hp,aB,aP,aJ,hrg,hsc2,al,aw,aL,hzz]
       clear * - aU;omega
      ·
       linarith only[am,hH,aH,aT,ha,aM,ap,hcr1,aS,aq,hg1,hh,ao,aN,hp,hpb2,aB,aP,hrg,hsc2,al,aw,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aA,hcr1,aD,aq,hg1,hh,ao,aN,hp,hpb2,aB,hsc2,al,aw,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,hm,aG,aN,hp,hpb2,al,aw,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,aG,hp,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,aG,hp,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aH,aM,ap,hcr2,aq,hg1,hh,hm,aG,aN,hp,hpb2,aJ,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,aN,hp,hpb2,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aM,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,aN,hp,hpb2,al,aw,aK,av,hzd0,hzz]
   ·have aC:1<=pb:=by clear * - hpb1 hpb2;omega
    rcases aR with ⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩|⟨hcr1,hcr2⟩
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr1,aD,aq,hg1,hh,ao,aN,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      rcases hrg with hrg|hrg
      ·
       linarith only[am,aH,aT,ha,ap,hcr1,aS,aq,hg1,hh,ao,hp,hpb2,aC,aB,aP,aJ,hrg,hsc2,al,aw,aL,hzz]
      ·
       linarith only[am,hH,aH,aT,aM,ap,hcr1,aS,aq,hg1,hh,ao,aN,hpb2,aC,aB,aP,hrg,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,aM,aA,hcr1,aD,aq,hg1,hh,ao,aN,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hP,aM,ap,aD,aq,aF,hg1,hh,ao,hp,hpb2,aC,aB,hsc2,al,aY,av,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hpb2,aC,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hpb2,aC,al,aw,aK,av,hzd0,hzz]
    ·
     rcases aI with ⟨hg1,hzz⟩|⟨hg1,hzd0,hzz⟩|⟨hg1,hzd0,hzz⟩
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,aM,ap,hcr2,aD,aq,hg1,hh,ao,aN,hpb2,aC,aB,hsc2,al,aw,aL,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,ap,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hpb2,aC,al,aw,aK,av,hzd0,hzz]
     ·have ak:(-1)<=e2:=by clear * - ho al hzz;omega
      linarith only[am,hH,ha,aA,hcr1,hcr2,aD,aq,aF,hg1,hh,hp,hpb2,aC,al,aw,aK,av,hzd0,hzz]
private theorem hcr_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (n.crossPolynomial=n.firstNumerator+n.secondDenominator/\
   n.firstNumerator+n.secondDenominator<=n.secondNumerator+n.firstDenominator)\/
  (n.crossPolynomial=n.secondNumerator+n.firstDenominator/\
   n.secondNumerator+n.firstDenominator<=n.firstNumerator+n.secondDenominator)\/
  (n.firstNumerator+n.secondDenominator=n.secondNumerator+n.firstDenominator/\
   n.firstNumerator+n.secondDenominator<=n.crossPolynomial):=by
 have h1:=data.cross_low
 have h2:=data.cross_upper_first
 have h3:=data.cross_upper_second
 omega
private theorem hep_of (n:TerminalPointNumbers):
  2*n.halfPole-n.effectivePole=0\/2*n.halfPole-n.effectivePole=1:=by
 unfold TerminalPointNumbers.halfPole;omega
private theorem hsc_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (2*n.effectivePole<=n.wronskianOrder/\n.shiftedLoss<=2*k.lowAllowance)\/
  (n.wronskianOrder<=2*n.effectivePole/\
   n.shiftedLoss<=2*n.effectivePole-n.wronskianOrder+2*k.lowAllowance):=by
 have h:=data.shift_cap
 rcases le_total (2*n.effectivePole) n.wronskianOrder with hle|hle
 ·left;exact ⟨hle,by rw[max_eq_left (by omega)] at h;omega⟩
 ·right;exact ⟨hle,by rw[max_eq_right (by omega)] at h;omega⟩
private theorem hpe_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (n.halfPole<=n.wronskianOrder-n.effectivePole/\
   n.halfPole-k.lowAllowance<=n.leading+2*n.firstDirection)\/
  n.wronskianOrder-n.effectivePole-k.lowAllowance-n.leading=2*n.firstDirection:=by
 by_cases h:n.halfPole>n.wronskianOrder-n.effectivePole
 ·exact Or.inr (data.polar_exact h)
 ·left
  have ak:n.halfPole<=n.wronskianOrder-n.effectivePole:=le_of_not_gt h
  have hp:=data.polar_lower
  rw[min_eq_left ak] at hp
  exact ⟨ak,hp⟩
private theorem hpb_of {k:TerminalSiteKind} {n:TerminalPointNumbers}:
  let rem:=n.wronskianOrder-n.halfPole-n.middle-k.lowAllowance
  (rem<=0/\n.middlePayment k.lowAllowance=0)\/
  (0<=rem/\2*n.middlePayment k.lowAllowance-rem=0)\/
  (0<=rem/\2*n.middlePayment k.lowAllowance-rem=1):=by
 dsimp only[TerminalPointNumbers.middlePayment]
 set rem:=n.wronskianOrder-n.halfPole-n.middle-k.lowAllowance
 rcases le_total rem 0 with hle|hle
 ·left;exact ⟨hle,by rw[max_eq_left hle];decide⟩
 ·right
  rw[max_eq_right hle]
  omega
theorem TerminalPointRows.uCV3 {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n) (az orderH charge:ℤ) (hH:16<=orderH)
  (ratioOrder:4*az=n.secondDenominator+4*n.terminalDenominator +
   3*n.terminalVOrder-n.resultantDirection-n.finalSource)
  (chargeNonnegative:0<=charge) (chargeLower:n.secondNumerator-orderH<=charge)
  (ap:n.secondNumerator<=0\/orderH<=n.secondNumerator)
  (av:n.secondNumerator<=orderH\/2*orderH<=n.secondNumerator)
  (ratioGap:16*az<=5*orderH\/6*orderH<=16*az):
  11*(n.secondNumerator-n.firstDirection)<=3*n.determinant+30*n.terminalDenominator+6*n.finalSource+3*charge+k.u4o:=by
 have hsc:=hsc_of data
 have ao:=hpe_of data
 have am:=hpb_of (k:=k) (n:=n)
 have aA:k.isNode=0 →
   (n.secondNumerator=0/\n.finalSource=0)\/(n.secondNumerator=0/\n.finalSource=1)\/
   (n.secondNumerator=orderH/\n.secondDenominator=0/\n.finalSource=0)\/
   (2*orderH<=n.secondNumerator/\n.secondDenominator=0/\n.finalSource=0):=by
  intro hk
  have aB:=data.second_numerator_nonneg
  rcases ap with h0|h1
  ·have h0':n.secondNumerator=0:=by omega
   rcases data.second_source_simple with hz|hz
   ·exact Or.inl ⟨h0',hz⟩
   ·exact Or.inr (Or.inl ⟨h0',hz⟩)
  ·have aw:n.secondDenominator=0:=by rcases data.coprime_second with h|h<;>omega
   have aq:=data.exteriorY1 hk (by omega)
   rcases av with hle|hge
   ·exact Or.inr (Or.inr (Or.inl ⟨by omega,aw,aq⟩))
   ·exact Or.inr (Or.inr (Or.inr ⟨hge,aw,aq⟩))
 have al:k.isNode=1 →
   (n.secondNumerator=0/\n.finalSource=0)\/
   (n.secondNumerator=orderH/\n.secondDenominator=0/\n.finalSource=1)\/
   (2*orderH<=n.secondNumerator/\n.secondDenominator=0/\n.finalSource=1):=by
  intro hk
  have aB:=data.second_numerator_nonneg
  have aq:=data.originY1 hk
  rcases ap with h0|h1
  ·have h0':n.secondNumerator=0:=by omega
   rw[h0'] at aq;simp at aq;exact Or.inl ⟨h0',aq⟩
  ·have aw:n.secondDenominator=0:=by rcases data.coprime_second with h|h<;>omega
   rw[if_pos (by omega)] at aq
   rcases av with hle|hge
   ·exact Or.inr (Or.inl ⟨by omega,aw,aq⟩)
   ·exact Or.inr (Or.inr ⟨hge,aw,aq⟩)
 cases k with
 | exterior=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc ao am ⊢
  have ak:=a7
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (aA rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
 | high=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc ao am ⊢
  have ak:=a8
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inl rfl);omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (al rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
 | exception=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc ao am ⊢
  have ak:=a9
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inr (Or.inl rfl));omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (al rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
 | three=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc ao am ⊢
  have ak:=ab
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.three_leading rfl) (data.three_middle rfl)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.three_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (al rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
 | one=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_one] at hsc ao am ⊢
  have ak:=ai
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.one_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (al rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
 | zero=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_one] at hsc ao am ⊢
  have ak:=aj
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc ao (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) am
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.zero_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (al rfl) ratioGap
  simpa [TerminalPointNumbers.kJH] using ak
