import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixTwo63L5K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:2∣τ) (jl:l=5):
 864759*(a%2)≤327008*(8*a+20*ρ-8*τ)+1458596*H-74660*a+1240*y-1383929*τ+1995029*max 0 (τ-2)+3404929+74120*i+407463*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 clear s
 by_contra bad
 have g:a≤8*a+20*ρ-8*τ+H+14:=by clear * - d pol mh;omega
 have short:τ<10:=by clear * - bad hn mn d g mh hy;omega
 rcases (show τ= 0∨τ= 2∨τ= 4∨τ= 6∨τ= 8 by clear * - dv ht short;omega) with eqτ|eqτ|eqτ|eqτ|eqτ
 ·subst τ
  have ds:8*a+20*ρ-8*0= -8∨8*a+20*ρ-8*0= -4:=by clear * - bad hn mn d g mh hy;omega
  rcases ds with eqD|eqD
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤3:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤7:=by clear * - hh eqD pol;omega
   have rr:ρ= -1∨ρ= -3:=by clear * - ha aa eqD;omega
   rcases rr with hr|hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*2= -8∨8*a+20*ρ-8*2= -4∨8*a+20*ρ-8*2= 0∨8*a+20*ρ-8*2= 4∨8*a+20*ρ-8*2= 8:=by clear * - bad hn mn d g mh hy;omega
  rcases ds with eqD|eqD|eqD|eqD|eqD
  ·have hh:H≤2:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤3:=by clear * - hh eqD pol;omega
   have rr:ρ= 0:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤3:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤3:=by clear * - hh eqD pol;omega
   have rr:ρ= 0:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤4:=by clear * - hh eqD pol;omega
   have rr:ρ= 1:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤8:=by clear * - hh eqD pol;omega
   have rr:ρ= 0∨ρ= -2:=by clear * - ha aa eqD;omega
   rcases rr with hr|hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*4= -8∨8*a+20*ρ-8*4= -4∨8*a+20*ρ-8*4= 0∨8*a+20*ρ-8*4= 4:=by clear * - bad hn mn d g mh hy;omega
  rcases ds with eqD|eqD|eqD|eqD
  ·have hh:H≤1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤2:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤2:=by clear * - hh eqD pol;omega
   have rr:ρ= 1:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤3:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤4:=by clear * - hh eqD pol;omega
   have rr:ρ= 1:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*6= -8∨8*a+20*ρ-8*6= -4∨8*a+20*ρ-8*6= 0:=by clear * - bad hn mn d g mh hy;omega
  rcases ds with eqD|eqD|eqD
  ·have hh:H≤0:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤1:=by clear * - hh eqD pol;omega
   have rr:ρ= 2:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤1:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤2:=by clear * - hh eqD pol;omega
   have rr:ρ= 2:=by clear * - ha aa eqD;omega
   rcases rr with hr<;>omega
 ·subst τ
  have ds:8*a+20*ρ-8*8= -8:=by clear * - bad hn mn d g mh hy;omega
  have eqD:=ds
  ·have hh:H≤-1:=by clear * - eqD bad hn mn d g mh hy;omega
   have aa:a≤0:=by clear * - hh eqD pol;omega
   clear * - ha aa eqD;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
