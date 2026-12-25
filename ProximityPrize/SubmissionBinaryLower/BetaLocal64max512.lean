import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem cmax512_0 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (ds:Deep64 0 a ρ τ y t ψ) (dv:512∣τ) (jl:l=4):
 872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a-1024000*y+4878*τ+6872758+139752*i+586980*m:=by
 have yy:1024000*y≤2000*τ:=by
  have yn:=s.node (by decide)
  have ht:=s.ht
  split_ifs at yn <;> omega
 have bound:872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a+2878*τ+6872758+139752*i+586980*m:=by
  have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
  have mh:=s.low (by decide)
  obtain ⟨d,pol⟩:=s.z rfl
  clear * - ha ht mh mn hn d pol
  omega
 linarith only[bound,yy]
theorem cmax512_1 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (ds:Deep64 1 a ρ τ y t ψ) (dv:512∣τ) (jl:l=4):
 872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a-1024000*y+4878*τ+3373011+139752*i+586980*m:=by
 have yy:1024000*y≤2000*τ:=by
  have yn:=s.node (by decide)
  have ht:=s.ht
  split_ifs at yn <;> omega
 have bound:872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a+2878*τ+3373011+139752*i+586980*m:=by
  have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
  have mh:=s.low (by decide)
  obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
  by_cases de:8*a+20*ρ-8*τ= -8
  · obtain ⟨hp,hh⟩:=pos de
    have big:512≤τ:=by clear * - hp dv;omega
    by_contra! no
    have fixed:τ=512∧a=1∧H≤23:=by
     have pay:=s.one rfl
     clear * - no pay hh big mn hn ha de dv
     omega
    obtain ⟨rfl,rfl,small⟩:=fixed
    have hy:=s.node (by decide)
    have eq:ρ=204:=by clear * - de;omega
    have odds:=(s.hard (by omega) (by decide) (by omega)).more (by omega)
    unfold root2 root1 at odds
    have f:=s.fl (by omega)
    have rz:=f.rz (by omega)
    have sz:=f.sz (by omega)
    have uz:=f.uz (by omega)
    clear * - eq hy hh small tt odds rz uz sz
    omega
  clear * - ha ht mh mn hn d pol de
  omega
 linarith only[bound,yy]
theorem cmax512_2 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (ds:Deep64 2 a ρ τ y t ψ) (dv:512∣τ) (jl:l=4):
 872902*(a%2)+(if 1≤a then 124143 else 0)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a-1024000*y+4878*τ+139752*i+586980*m:=by
 have yy:1024000*y≤2000*τ:=by
  have yn:=s.node (by decide)
  have ht:=s.ht
  split_ifs at yn <;> omega
 have bound:872902*(a%2)+(if 1≤a then 124143 else 0)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a+2878*τ+139752*i+586980*m:=by
  have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
  have mh:=s.mid (by decide)
  obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
  by_cases zero:8*a+20*ρ-8*τ=0
  · have p:=pos zero
    clear * - ha ht mh mn hn zero p dv
    omega
  have hi:4≤8*a+20*ρ-8*τ:=by clear * - zero d;omega
  clear * - ha ht mh mn hn hi pol dv
  omega
 linarith only[bound,yy]
theorem cmax512_3 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (ds:Deep64 3 a ρ τ y t ψ) (dv:512∣τ) (jl:l=4):
 872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a-1024000*y+4878*τ-3992945:=by
 have yy:1024000*y≤2000*τ:=by
  have yn:=s.node (by decide)
  have ht:=s.ht
  split_ifs at yn <;> omega
 have bound:872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a+2878*τ-3992945:=by
  have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
  have mh:=s.mid (by decide)
  obtain ⟨d,sim,tr⟩:=s.tri rfl
  clear * - ha ht mh mn hn d sim
  omega
 linarith only[bound,yy]
theorem cmax512_4 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (ds:Deep64 4 a ρ τ y t ψ) (dv:512∣τ) (jl:l=4):
 872902*(a%2)≤499866*(8*a+20*ρ-8*τ)+1076*H-4*a-1024000*y+4878*τ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 by_cases zero:8*a+20*ρ-8*τ=0
 · have z4:τ=0→a=0:=(s.extra rfl).2.2.1 zero
   have hy:y=0:=by
    by_cases h:τ=0
    ·have hz:=z4 h
     have az:=(s.fl (by omega)).az (by omega)
     clear * - h hz zero yh yl az
     omega
    exact yu (by omega)
   clear * - ht dv mh ha zero pol yh z4 hy
   omega
 have hi:4≤8*a+20*ρ-8*τ:=by clear * - zero d;omega
 clear * - ha ht mh mn hn hi pol dv yh
 omega
theorem certmax512 {h:ℤ} {l:ℕ} (level:512∣h) (big:512≤h) (jl:l=4):
 Check64 ⟨499866,1076,-4,-1024000,4878,0,0⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m ψ row ds dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cmax512_0 row ds dw jl;simp [low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax512_1 row ds dw jl;simp [low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax512_2 row ds dw jl;simp [low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax512_3 row ds dw jl;simp [low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax512_4 row ds dw jl;simp [low,Rate.pen,Rate.node,Mix.eval];omega
theorem paymax512 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B) (extra:8*U+4*h≤S)
 (invoice:∀ (p:Mix) (r:Rate),Check64 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:512∣h) (big:512≤h) (jl:l=4):
 Rate.paid (low false) 4004610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmax512 level big jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,extra,big]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
