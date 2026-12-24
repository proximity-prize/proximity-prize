import ProximityPrize.SubmissionBinaryLower.BetaSite62

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 4000000
section
theorem c13new_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4):
 848757*(a%2)≤500000*(8*a+20*ρ-8*τ)+58617*H-58617*a+479827*y+1014*τ+6966190+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 have py:0≤y:=by clear * - hy;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+14:=by clear * - d mh pol;omega
 clear * - ht ha hn mn mh py d pol1;omega
theorem c13new_1 {h:ℤ} {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (e96:τ=96→h≤64) (dv:32∣τ) (jl:l=4):
 848757*(a%2)≤500000*(8*a+20*ρ-8*τ)+58617*H-58617*a+479827*y+1014*τ+5067*max 0 (τ-h)+3431185+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have last:=b.more (by omega);unfold root2 root1 at last
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - e96 lo hard tt dv shortH hn mn minA pp par st tip odd plus sz rz uz last ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_cases hhi:τ-10*v-1+9≤t
  · clear * - hhi hn mn lo;omega
  have h15:t=τ-10*v∨t=τ-10*v+1∨t=τ-10*v+2∨t=τ-10*v+3∨t=τ-10*v+4∨t=τ-10*v+5∨t=τ-10*v+6∨t=τ-10*v+7:=by clear * - shortH hhi;omega
  rcases h15 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind -ring (liaSteps:=2000)
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 by_cases hτ:τ=0
 · rw[ite_eq_right (by omega:¬0<τ)] at hy
   have pol0:a≤8*a+20*ρ-8*τ+11:=by clear * - hτ pol;omega
   by_cases d4:8*a+20*ρ-8*τ= -4
   · have f7:=(first d4).1 hτ
     clear * - hτ ha hn mn mh hy d4 pol0 f7;omega
   · clear * - hτ ha hn mn mh hy low d4 pol0;omega
 · rw[ite_eq_left (by omega:0<τ)] at hy
   have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - hτ low mh pol;omega
   clear * - ht ha hn mn mh hy low pol1;omega
theorem c13new_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4):
 848757*(a%2)+(if 1≤a then 101349 else 0)≤500000*(8*a+20*ρ-8*τ)+58617*H-58617*a+479827*y+1014*τ+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega);have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have last:=b.more (by omega);unfold root2 root1 at last
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus uz last ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  grind -ring (liaSteps:=2000)
 grind -ring
theorem c13new_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4):
 848757*(a%2)≤500000*(8*a+20*ρ-8*τ)+58617*H-58617*a+479827*y+1014*τ-3627474+150996*i+732714*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 grind -ring
theorem c13new_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4):
 848757*(a%2)≤500000*(8*a+20*ρ-8*τ)+58617*H-58617*a+479827*y+1014*τ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt];clear * - ha ht y0 small dv;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big;omega
end
section
theorem cert13new {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=4) (band : h=32 ∨ h=64 ∨ (128:ℤ)∣h):
 Check ⟨500000,58617,-58617,479827,1014,5067,0⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have e96:τ=96→h≤64:=by
   intro hτ
   rcases band with rfl|rfl|dh
   · decide
   · decide
   · have:=dh.trans dv;omega
 interval_cases k
 ·have c:=c13new_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13new_1 row e96 dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13new_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13new_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13new_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay13new {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=4) (band : h=32 ∨ h=64 ∨ (128:ℤ)∣h):
 Rate.paid (low false) 3998898 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert13new level jl band)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60

