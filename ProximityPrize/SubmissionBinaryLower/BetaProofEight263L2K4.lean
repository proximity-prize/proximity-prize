import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight263L2K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=2):
 864759*(a%2)≤477371*(8*a+20*ρ-8*τ)+217406*H-36374*a+436960*y-181022*τ+226279*max 0 (τ-8)+212358*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have boost:=s.boost rfl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl corner;omega
  have even:a%2=0:=by
   by_cases gt:0<τ
   ·have y0:=yu gt
    clear * - y0 az corner;omega
   clear * - gt do0 corner ht;omega
  rw[corner,even]
  by_cases zero:τ=0
  ·subst τ
   by_cases hi:4≤a
   ·clear * - hi ge weak yl yh mh hn mn;omega
   have aa:a=0:=by clear * - ha corner hi;omega
   have rr:ρ=0:=by clear * - aa corner;omega
   by_cases enough:1≤H∨1≤y
   ·clear * - enough aa weak mh yl hn mn;omega
   have te:t=0:=by clear * - tt aa enough mh yl;omega
   have yy:y=0:=by clear * - yl enough;omega
   subst y;subst t;subst a;subst ρ;norm_num at pl
   clear * - pl mh hn mn;omega
  have gt:0<τ:=by clear * - zero ht;omega
  have big:8≤τ:=by clear * - gt dv;omega
  have ey:=yu gt
  subst y
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have line:4*a+τ=5*(τ-2*ρ):=by clear * - corner;omega
  have rmod:ρ%4=0:=by clear * - corner even dv;omega
  have res:(τ-2*ρ)%8=0:=by clear * - rmod dv;omega
  have far:40≤4*a+τ:=by clear * - res line big ha;omega
  by_cases high:a+1≤H
  ·clear * - high far ha weak hn mn;omega
  have te:t=a:=by clear * - tt ge high;omega
  rw[te] at pl
  have exactFee:0≤φ:=by
   have even2:(a+0+ρ-2*τ+a)%4=0:=by clear * - corner;omega
   clear * - even2 pl;omega
  clear * - exactFee far ha ge hn mn;omega
 by_cases lo:8*a+20*ρ-8*τ=4
 ·rw[lo]
  have cap:a≤H+7:=by clear * - lo pol mh yh;omega
  by_cases zero:τ=0
  ·clear * - zero cap weak mh yl hn mn;omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  have ey:=yu gt
  subst y
  have odd:a%2=1:=by clear * - az lo;omega
  have cap2:a≤H+4:=by clear * - lo pol mh;omega
  have hpos:1≤H:=by clear * - tt odd mh;omega
  rw[odd,max_eq_right (show 0≤τ-8 by omega)]
  by_cases hi:24≤τ
  ·clear * - cap2 hi weak hpos hn mn;omega
  by_contra bad
  have top:H≤4:=by clear * - cap2 big bad weak hn mn;omega
  have aa:a≤5:=by clear * - lo pol top;omega
  have near:τ=8∨τ=16:=by clear * - big hi dv;omega
  rcases near with et|et
  ·subst τ
   have av:a=1:=by clear * - lo aa odd ha;omega
   have hh:3≤H:=by clear * - tt sz av mh;omega
   clear * - av hh weak hn mn bad;omega
  subst τ
  clear * - lo aa odd ha;omega
 have high:8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have cap:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high yh;omega
 clear * - high cap weak mh yl hn mn
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
