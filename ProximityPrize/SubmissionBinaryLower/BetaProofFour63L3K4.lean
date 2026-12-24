import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixFour63L3K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 864759*(a%2)≤398676*(8*a+20*ρ-8*τ)+810592*H+167658*y-810588*τ+1329357*max 0 (τ-4)+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 clear s f
 by_contra bad
 have g:a≤8*a+20*ρ-8*τ+H+14:=by clear * - d pol mh yh;omega
 have short:τ<12:=by clear * - bad hn mn d g mh yl;omega
 rcases (show τ= 0∨τ= 4∨τ= 8 by clear * - dv ht short;omega) with eqτ|eqτ|eqτ
 ·subst τ
  have ds:8*a+20*ρ-8*0= 0:=by clear * - bad hn mn d g mh yl;omega
  have eqD:=ds
  ·have hh:H≤1:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤3:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 0:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*4= 0∨8*a+20*ρ-8*4= 4∨8*a+20*ρ-8*4= 8:=by clear * - bad hn mn d g mh yl;omega
  rcases ds with eqD|eqD|eqD
  ·have hh:H≤5:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤5:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 0:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤3:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤7:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 1∨ρ= -1:=by clear * - ha aa eqD;omega
   rcases rr with hr|hr<;>omega
  ·have hh:H≤1:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤11:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 2∨ρ= 0∨ρ= -2:=by clear * - ha aa eqD;omega
   rcases rr with hr|hr|hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*8= 0∨8*a+20*ρ-8*8= 4:=by clear * - bad hn mn d g mh yl;omega
  rcases ds with eqD|eqD
  ·have hh:H≤2:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤3:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 2:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh yl;omega
   have aa:a≤7:=by clear * - hh eqD pol yh;omega
   have rr:ρ= 3∨ρ= 1:=by clear * - ha aa eqD;omega
   rcases rr with hr|hr<;>omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
