import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight3463L4K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=4):
 864759*(a%2)≤498746*(8*a+20*ρ-8*τ)+10032*H+486638*y-10025*τ+53439*max 0 (τ-8)+40106*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases small:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl small;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az small
    omega
   clear * - hpos do0 small ht
   omega
  rw[small,odd]
  have plus:τ-8≤max 0 (τ-8):=le_max_right _ _
  by_cases yes:0<y
  ·clear * - yes ge yl yh yu ht ha mh hn mn weak
   omega
  have y0:y=0:=by omega
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - small;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - small;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd ht hn mn dv pl weak sz rz uz
  by_cases zero:τ=0
  ·subst τ
   by_cases wide:4≤a
   ·clear * - ge wide weak hn mn;omega
   have eq:a=0:=by clear * - ea ha wide;omega
   have vv:v=0:=by clear * - ea eq;omega
   subst v;subst a
   by_cases high:2≤t
   ·clear * - high weak hn mn;omega
   have tt:t=0:=by clear * - ge high sz;omega
   subst t;norm_num at pl;omega
  have large:8≤τ:=by clear * - ht dv zero;omega
  by_cases big:16≤τ
  ·clear * - big ge weak ha hn mn;omega
  have eq:τ=8:=by clear * - large dv big;omega
  subst τ
  by_cases wide:12≤a
  ·clear * - ge wide weak hn mn;omega
  have vv:v=0:=by clear * - ea odd ha wide;omega
  subst v;subst a
  by_cases high:10≤t
  ·clear * - high weak hn mn;omega
  have tt:t=8:=by clear * - ge high sz;omega
  subst t;norm_num at pl;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - small d;omega
 have ge:a≤8*a+20*ρ-8*τ+H+3:=by clear * - pol mh yh big;omega
 clear * - big ge ht mh yl ha hn mn weak
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
