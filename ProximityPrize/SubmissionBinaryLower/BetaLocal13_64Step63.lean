import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
theorem c13_64_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+105633*H-105633*a+400695*y-13179*τ+26262*max 0 (τ-64)+7052653+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 have py:0≤y:=by clear * - hy;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+14:=by clear * - d mh pol;omega
 by_cases hp:τ=0
 · clear * - ha hn mn mh hy hp pol d tt;omega
 have hH:a≤H+(8*a+20*ρ-8*τ)+14:=pol1
 have sh:y=1:=by omega
 by_cases e:8*a+20*ρ-8*τ= -12
 · have bound:a≤H+1:=by clear * - ha pol hp e;omega
   have even:a%2=0:=by clear * - az e sh;omega
   clear * - ht ha hn mn mh sh e bound even;omega
 have low:-8≤8*a+20*ρ-8*τ:=by clear * - d e;omega
 clear * - ht ha hn mn mh sh low hH;omega
theorem c13_64_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+105633*H-105633*a+400695*y-13179*τ+26262*max 0 (τ-64)+3479585+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have last:=b.more (by omega);have new:=b.higher (by omega);unfold root2 root1 at last new
  have lo:64≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus sz rz uz last new ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_cases high:τ-10*v-1+11≤t
  · clear * - lo high hn mn pp minA;omega
  have split:t=τ-10*v-1+1∨t=τ-10*v-1+3∨t=τ-10*v-1+5∨t=τ-10*v-1+7∨t=τ-10*v-1+9:=by clear * - high shortH sz dv;omega
  have zz:t=τ-10*v-1+1∨t=τ-10*v-1+5∨t=τ-10*v-1+9:=by clear * - split rz;omega
  clear split high
  rcases zz with rfl|rfl|rfl <;> grind -ring (liaSteps:=3500)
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
   clear * - ht ha hn mn mh hy low pol hτ az dv tt
   by_cases d4:8*a+20*ρ-8*τ= -4
   · have even:a%2=0:=by omega
     omega
   omega
theorem c13_64_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4):
 839773*(a%2)+(if 1≤a then 90138 else 0)≤500000*(8*a+20*ρ-8*τ)+105633*H-105633*a+400695*y-13179*τ+26262*max 0 (τ-64)+8796*i+1691176*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega)
  have tip:=b.tip (by omega);have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have last:=b.more (by omega);have new:=b.higher (by omega);unfold root2 root1 at last new
  have lo:64≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus sz rz uz last new ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_cases high:τ-10*v-5+9≤t
  · clear * - lo high hn mn pp minA;omega
  have split:t=τ-10*v-5+1∨t=τ-10*v-5+3∨t=τ-10*v-5+5∨t=τ-10*v-5+7:=by clear * - high shortH sz dv;omega
  have zz:t=τ-10*v-5+3∨t=τ-10*v-5+7:=by clear * - split rz;omega
  clear split high
  rcases zz with rfl|rfl <;> grind -ring (liaSteps:=3500)
 clear * - hrd ht ha hn mn mh hy d pol az dv tt
 by_cases hτ:τ=0 <;> omega
theorem c13_64_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+105633*H-105633*a+400695*y-13179*τ+26262*max 0 (τ-64)-3876864:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 grind -ring
theorem c13_64_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4):
 839773*(a%2)≤500000*(8*a+20*ρ-8*τ)+105633*H-105633*a+400695*y-13179*τ+26262*max 0 (τ-64):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have uz:=f.uz (by omega)
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   have gain:0<τ→τ≤128→a+8≤H:=by
     intro posτ up
     by_cases same:a=H
     · have q:3≤a→False:=(s.extra rfl).2.2.2.1 zero same (by omega) (by omega) (by omega)
       have r:τ=32→a=2→False:=(s.extra rfl).2.2.2.2.1 zero same (by omega) (by omega)
       clear * - posτ up q r dv ha zero alt
       have smallτ:τ=64∨τ=128:=by omega
       have le:a≤2:=by by_contra! e;exact q e
       exfalso
       rcases smallτ with e|e
       · subst τ;omega
       · subst τ;omega
     clear * - zero dv alt small same tt y0 sz rz uz
     omega
   rw[zero,alt];clear * - ha ht y0 small dv gain;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big az tt dv yu
 by_cases h4:8*a+20*ρ-8*τ=4
 · by_cases small:τ=0 <;> omega
 omega
theorem cert13_64 {h:ℤ} {l:ℕ} (level:h=64) (jl:l=4):
 Check ⟨500000,105633,-105633,400695,-13179,26262,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c13_64_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13_64_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13_64_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13_64_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c13_64_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay13_64 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=64) (jl:l=4):
 Rate.paid tall 4011565 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert13_64 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
