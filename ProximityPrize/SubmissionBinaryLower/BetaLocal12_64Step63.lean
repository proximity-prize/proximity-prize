import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c12_64_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28452*H-28452*a+490516*y+339*τ+64461*φ+6921404+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c12_64_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28452*H-28452*a+490516*y+339*τ+64461*φ+3402153+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have pay3:=b.third jl;unfold root2 root1 at pay3
  have lo:64≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus pay3 pl sz rz weak ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  have t2:2≤t:=by clear * - minA shortH;omega
  by_cases ha2:2≤τ-10*v-1
  · have hi1:=pp ha2
    by_cases hq:((τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 + t) / 2 ≤ -2
    · have hφ:=pay3 hq t2
      have hn2:t+(τ-10*v-1+1+4*v-2*τ+t)/2<0:=by clear * - hq;omega
      have ho:=odd hn2
      by_cases hs:0 ≤ t + ((τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 + t) / 2
      · rw[ite_eq_left hs] at hφ
        by_cases htip1:5≤τ-10*v-1
        · by_cases htip2:3*(τ-10*v-1)≥2*t+3
          · by_cases htip3:τ-10*v-1+1+4*v-2*τ≤ -5
            · have hm1:=tip htip1 htip2 htip3;clear * - lo dv shortH hn mn minA hi1 hφ hq hs hm1 ho pl sz rz weak;omega
            · clear * - lo dv shortH hn mn minA hi1 hφ hq hs htip3 ho pl sz rz weak;omega
          · by_cases hn1:t+(τ-10*v-1+1+4*v-2*τ)<0
            · by_contra! no
              have hφl:4*φ≥ -(τ-10*v-1+1+4*v-2*τ+3*t)-4:=by clear * - hφ;omega
              have hql:τ-10*v-1+1+4*v-2*τ+3*t≤ -5:=by clear * - hq;omega
              have htip2':3*(τ-10*v-1)≤2*t+2:=by clear * - htip2;omega
              have hτhi:τ≤127:=by clear * - lo shortH hn mn minA htip1 hi1 hφl hql htip2' no;linarith
              have hτ64:τ=64:=by clear * - lo dv hτhi;omega
              subst τ;have hp1:=par hn1;clear * - shortH hn mn minA ha2 htip1 hi1 hφ hq hs htip2 ho hp1 pl sz rz weak no
              have hv:1≤v∧v≤5:=by omega
              obtain ⟨vlo,vhi⟩:=hv
              interval_cases v <;> omega
            · clear * - lo dv shortH hn mn minA ha2 htip1 hi1 hφ hq hs htip2 ho hn1 pl sz rz weak;omega
        · clear * - lo dv shortH hn mn minA hi1 hφ hq hs htip1 ho pl sz rz weak;omega
      · rw[ite_eq_right hs] at hφ
        by_cases htip1:5≤τ-10*v-1
        · by_cases htip2:3*(τ-10*v-1)≥2*t+3
          · by_cases htip3:τ-10*v-1+1+4*v-2*τ≤ -5
            · have hm1:=tip htip1 htip2 htip3;clear * - lo dv shortH hn mn minA hi1 hφ hq hs hm1 ho pl sz rz weak;omega
            · clear * - lo dv shortH hn mn minA hi1 hφ hq hs htip3 ho pl sz rz weak;omega
          · by_cases hn1:t+(τ-10*v-1+1+4*v-2*τ)<0
            · by_contra! no
              have hτhi:τ≤80:=by clear * - lo shortH hn mn minA htip1 hi1 hφ hs htip2 no;omega
              have hτ64:τ=64:=by clear * - lo dv hτhi;omega
              subst τ;have hp1:=par hn1;clear * - shortH hn mn minA ha2 htip1 hi1 hφ hq hs htip2 ho hp1 pl sz rz weak no;omega
            · clear * - lo dv shortH hn mn minA ha2 htip1 hi1 hφ hq hs htip2 ho hn1 pl sz rz weak;omega
        · clear * - lo dv shortH hn mn minA hi1 hφ hq hs htip1 ho pl sz rz weak;omega
    · have ht3:3≤t:=by clear * - ha2 shortH;omega
      by_cases hpl:3≤t+(τ-10*v-1+1+4*v-2*τ+t)/2
      · have hm1:=plus ha2 ht3 hpl;clear * - lo dv shortH hn mn minA hi1 hm1 hq pl sz rz weak;omega
      · by_cases hst:3≤t+(τ-10*v-1+1+4*v-2*τ)
        · have hm1:=st ha2 ht3 hst;clear * - lo dv shortH hn mn minA hi1 hm1 hq pl sz rz weak;omega
        · by_cases htip1:5≤τ-10*v-1
          · by_cases htip2:3*(τ-10*v-1)≥2*t+3
            · by_cases htip3:τ-10*v-1+1+4*v-2*τ≤ -5
              · have hm1:=tip htip1 htip2 htip3;clear * - lo dv shortH hn mn minA ha2 hi1 hm1 hq pl sz rz weak;omega
              · clear * - lo dv shortH hn mn minA ha2 hi1 hpl hst hq htip1 htip2 htip3 pl sz rz weak;omega
            · by_contra! no
              have hτhi:τ≤127:=by clear * - lo shortH hn mn minA htip1 hi1 hpl hst hq htip2 weak no dv pl sz rz par odd;grind -ring
              have hτ64:τ=64:=by clear * - lo dv hτhi;omega
              subst τ
              by_cases hn2:t+(64-10*v-1+1+4*v-2*64+t)/2<0
              · have ho:=odd hn2
                by_cases hn1:t+(64-10*v-1+1+4*v-2*64)<0
                · have hp1:=par hn1;clear * - shortH hn mn minA ha2 hi1 hpl hst hq htip1 htip2 hn2 ho hp1 pl sz rz weak no;omega
                · clear * - shortH hn mn minA ha2 hi1 hpl hst hq htip1 htip2 hn2 ho hn1 pl sz rz weak no;omega
              · by_cases hn1:t+(64-10*v-1+1+4*v-2*64)<0
                · have hp1:=par hn1;clear * - shortH hn mn minA ha2 hi1 hpl hst hq htip1 htip2 hn2 hp1 pl sz rz weak no;omega
                · clear * - shortH hn mn minA ha2 hi1 hpl hst hq htip1 htip2 hn2 hn1 pl sz rz weak no;omega
          · by_cases hn2:t+(τ-10*v-1+1+4*v-2*τ+t)/2<0
            · have ho:=odd hn2
              by_cases hn1:t+(τ-10*v-1+1+4*v-2*τ)<0
              · have hp1:=par hn1;clear * - lo dv shortH hn mn minA ha2 hi1 hpl hst hq htip1 hn2 ho hp1 pl sz rz weak;omega
              · clear * - lo dv shortH hn mn minA ha2 hi1 hpl hst hq htip1 hn2 ho hn1 pl sz rz weak;omega
            · by_cases hn1:t+(τ-10*v-1+1+4*v-2*τ)<0
              · have hp1:=par hn1;clear * - lo dv shortH hn mn minA ha2 hi1 hpl hst hq htip1 hn2 hp1 pl sz rz weak;omega
              · clear * - lo dv shortH hn mn minA ha2 hi1 hpl hst hq htip1 hn2 hn1 pl sz rz weak;omega
  · by_cases hq:((τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 + t) / 2 ≤ -2
    · have hφ:=pay3 hq t2
      by_cases hs:0 ≤ t + ((τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 + t) / 2
      · rw[ite_eq_left hs] at hφ;clear * - lo dv shortH hn mn minA ha2 hφ hs pl sz rz weak;omega
      · rw[ite_eq_right hs] at hφ;clear * - lo dv shortH hn mn minA ha2 hφ hs pl sz rz weak;omega
    · clear * - lo dv shortH hn mn minA ha2 hq pl sz rz weak;omega
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c12_64_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 863960*(a%2)+(if 1≤a then 114520 else 0)≤500000*(8*a+20*ρ-8*τ)+28452*H-28452*a+490516*y+339*τ+64461*φ+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by clear * - ha hi hy hard bound tt par st;omega
  have tip:=b.tip (by omega);have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have pay3:=b.third jl;unfold root2 root1 at pay3
  have lo:64≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st deep tip odd plus pay3 pl sz rz weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring (liaSteps:=3500)
 grind -ring (liaSteps:=2500)
theorem c12_64_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28452*H-28452*a+490516*y+339*τ+64461*φ-3585225:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 grind -ring (liaSteps:=2500)
theorem c12_64_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 863960*(a%2)≤500000*(8*a+20*ρ-8*τ)+28452*H-28452*a+490516*y+339*τ+64461*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega);have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 ·by_cases hτ0:τ=0
  ·have a0:=e0 zero hτ0
   have r0:ρ=0:=by omega
   subst a;subst ρ;subst τ
   clear * - yl yh tt mh weak pl
   by_cases p:0<t
   ·omega
   have tj:t=0:=by omega
   have yj:y=0:=by omega
   subst t;subst y;norm_num at pl;omega
  have hτ:64≤τ:=by clear * - ht dv hτ0;omega
  have y0:=yu (by omega)
  obtain ⟨small,odd⟩:=pos (by omega) zero
  have alt:a%2=0:=by clear * - az zero y0;omega
  have diff:=fun eq:a=H=>ec zero eq (by omega) (by omega) (by omega)
  by_cases equal:a=H
  ·have a2:a≤2:=by by_contra! hi;exact diff equal hi
   by_cases e1:τ=64
   ·clear * - e1 a2 zero alt ha;omega
   have hi:128≤τ:=by clear * - dv hτ e1;omega
   have h192:192≤τ:=by
     have ne:τ≠128:=by intro ne;subst τ;clear * - zero alt ha a2;omega
     clear * - hi dv ne;omega
   clear * - h192 equal zero y0 weak alt ha;omega
  clear * - equal small ha zero alt hτ dv y0 tt weak sz;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
theorem cert12_64 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 Check ⟨500000,28452,-28452,490516,339,0,64461⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=c12_64_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_1 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay12_64 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid (low false) 3999122 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert12_64 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
