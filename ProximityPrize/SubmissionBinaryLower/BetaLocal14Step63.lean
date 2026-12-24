import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c14_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 863960*(a%2)≤481228*(8*a+20*ρ-8*τ)+212715*H-62539*a+430379*y-156756*τ+240017*max 0 (τ-16)+6921404+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 by_cases hp:τ=0
 · subst τ;grind -ring
 have h16:16≤τ:=by omega
 by_cases eq:8*a+20*ρ-8*τ= -12
 · have even:a%2=0:=by clear * - h16 az eq hy;omega
   have hH:a≤H+1:=by omega
   by_cases e:τ=16
   · subst τ;grind -ring
   have hg:32≤τ:=by omega
   omega
 have low:-8≤8*a+20*ρ-8*τ:=by clear * - d eq;omega
 have ye:y=1:=by omega
 subst y
 by_cases base:τ=16
 · subst τ
   by_cases e8:8*a+20*ρ-8*16= -8
   · rw[e8]
     have par:a%2=1:=by clear * - e8 az;omega
     rw[par]
     obtain ⟨v,hv⟩:2∣ρ-0:=by clear * - e8;omega
     have er:ρ=2*v+0:=by omega
     clear hv;subst ρ
     have ea:a=16-5*v+-1:=by clear * - e8;omega
     clear * - ha mh hn mn pol tt ea par sz rz
     subst a;grind -ring (liaSteps:=4000)
   have hD:-4≤8*a+20*ρ-8*16:=by clear * - low e8;omega
   clear * - hD ha mh hn mn pol;omega
 have hg:32≤τ:=by omega
 clear * - hg ha mh hn mn pol low;omega
theorem c14_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 863960*(a%2)≤481228*(8*a+20*ρ-8*τ)+212715*H-62539*a+430379*y-156756*τ+240017*max 0 (τ-16)+3402153+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)];rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus ao sz rz
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  have level:τ=16∨τ=32∨τ=48∨64≤τ:=by clear * - lo dv;omega
  rcases level with rfl|rfl|rfl|high
  · grind -ring (liaSteps:=4000)
  · grind -ring (liaSteps:=4000)
  · grind -ring (liaSteps:=4000)
  clear * - high hn mn minA shortH;omega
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
   have h16:16≤τ:=by omega
   clear * - ha hn mn mh hy low pol dv tt az sz rz h16
   have ye:y=1:=by omega
   subst y
   by_cases base:τ=16
   · subst τ
     by_cases e4:8*a+20*ρ-8*16= -4
     · rw[e4]
       have par:a%2=0:=by clear * - e4 az;omega
       rw[par]
       obtain ⟨v,hv⟩:2∣ρ-1:=by clear * - e4;omega
       have er:ρ=2*v+1:=by omega
       clear hv;subst ρ
       have ea:a=16-5*v+-3:=by clear * - e4;omega
       clear * - ha mh hn mn pol tt ea par sz rz
       subst a;grind -ring (liaSteps:=4000)
     by_cases e0:8*a+20*ρ-8*16= 0
     · rw[e0]
       have par:a%2=1:=by clear * - e0 az;omega
       rw[par]
       obtain ⟨v,hv⟩:2∣ρ-0:=by clear * - e0;omega
       have er:ρ=2*v+0:=by omega
       clear hv;subst ρ
       have ea:a=16-5*v+0:=by clear * - e0;omega
       clear * - ha mh hn mn pol tt ea par sz rz
       subst a;grind -ring (liaSteps:=4000)
     have hD:4≤8*a+20*ρ-8*16:=by clear * - low e4 e0;omega
     clear * - hD ha mh hn mn pol;omega
   have hg:32≤τ:=by omega
   by_cases foo:τ=32
   · subst τ
     by_cases e4:8*a+20*ρ-8*32= -4
     · rw[e4];have al:a%2=0:=by clear * - e4 az;omega
       rw[al];clear * - e4 pol ha mh hn mn tt sz rz;omega
     have e0:0≤8*a+20*ρ-8*32:=by omega
     clear * - e0 ha mh hn mn pol;omega
   have hg2:48≤τ:=by omega
   clear * - hg2 ha mh hn mn pol low;omega
theorem c14_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 863960*(a%2)+(if 1≤a then 114520 else 0)≤481228*(8*a+20*ρ-8*τ)+212715*H-62539*a+430379*y-156756*τ+240017*max 0 (τ-16)+148174*i+854876*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega);have odd:=b.odd (by omega);have plus:=b.plus (by omega);unfold root1 at odd plus
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-16)];rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus ao sz rz
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  have level:τ=16∨τ=32∨τ=48∨64≤τ:=by clear * - lo dv;omega
  rcases level with rfl|rfl|rfl|high
  · grind -ring (liaSteps:=4000)
  · grind -ring (liaSteps:=4000)
  · grind -ring (liaSteps:=4000)
  clear * - high hn mn minA shortH;omega
 have sharp:=s.double63
 by_cases hp:τ=0
 · subst τ;grind -ring
 have hb:4≤8*a+20*ρ-8*τ:=by clear * - hp ht hrd d;omega
 have h16:16≤τ:=by omega
 have sh:=sharp (by omega)
 clear * - ha hn mn tt mh dv hy az sz rz hb h16 sh
 have ye:y=1:=by omega
 subst y
 by_cases base:τ=16
 · subst τ
   by_cases e4:8*a+20*ρ-8*16= 4
   · rw[e4]
     have par:a%2=0:=by clear * - e4 az;omega
     rw[par]
     obtain ⟨v,hv⟩:2∣ρ-1:=by clear * - e4;omega
     have er:ρ=2*v+1:=by omega
     clear hv;subst ρ
     have ea:a=16-5*v+-2:=by clear * - e4;omega
     clear * - ha mh hn mn sh tt ea par sz rz
     subst a;grind -ring (liaSteps:=4000)
   have hD:8≤8*a+20*ρ-8*16:=by clear * - hb e4;omega
   clear * - hD ha mh hn mn sh;omega
 have hg:32≤τ:=by omega
 clear * - hg ha mh hn mn sh hb;omega
theorem c14_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 863960*(a%2)≤481228*(8*a+20*ρ-8*τ)+212715*H-62539*a+430379*y-156756*τ+240017*max 0 (τ-16)-3585225:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 grind -ring
theorem c14_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:3≤l∧l≤4):
 863960*(a%2)≤481228*(8*a+20*ρ-8*τ)+212715*H-62539*a+430379*y-156756*τ+240017*max 0 (τ-16):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega);have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have weak:0≤a:=ha
 by_cases zero:8*a+20*ρ-8*τ=0
 ·by_cases hτ0:τ=0
  ·have a0:=e0 zero hτ0
   have r0:ρ=0:=by omega
   clear * - a0 r0 hτ0 yl yh tt mh ha weak;omega
  have hτ:16≤τ:=by clear * - ht dv hτ0;omega
  have y0:=yu (by omega)
  obtain ⟨small,odd⟩:=pos (by omega) zero
  have alt:a%2=0:=by clear * - az zero y0;omega
  have diff:=fun eq:a=H=>ec zero eq (by omega) (by omega) (by omega)
  by_cases equal:a=H
  ·have a2:a≤2:=by by_contra! hi;exact diff equal hi
   by_cases e1:τ=16
   ·clear * - e1 a2 zero alt ha;omega
   have hi:32≤τ:=by clear * - dv hτ e1;omega
   have not32:=es zero equal (by omega) (by omega)
   clear * - hi equal zero y0 weak alt ha dv a2 not32
   have h48:48≤τ:=by
     by_contra! no
     have e:τ=32:=by clear * - no dv hi;omega
     specialize not32 e
     subst τ;have ane:a≠2:=not32;clear * - ane zero alt a2 ha;omega
   clear * - h48 ha equal zero y0 alt;omega
  have bond:a+8≤H:=by clear * - equal small zero alt dv y0 tt sz rz;omega
  clear * - bond small ha zero alt hτ dv y0
  by_cases e:τ=16 <;> omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 by_cases hp:τ=0
 · clear * - ha mh yl yh pol big hp;omega
 have h16:16≤τ:=by omega
 have ye:y=0:=yu (by clear * - h16;omega)
 subst y
 by_cases base:τ=16
 · subst τ
   by_cases e4:8*a+20*ρ-8*16= 4
   · rw[e4]
     have par:a%2=1:=by clear * - e4 az;omega
     rw[par]
     obtain ⟨v,hv⟩:2∣ρ-1:=by clear * - e4;omega
     have er:ρ=2*v+1:=by omega
     clear hv;subst ρ
     have ea:a=16-5*v+-2:=by clear * - e4;omega
     clear * - ha mh pol tt ea par sz rz
     subst a;grind -ring (liaSteps:=4000)
   by_cases e8:8*a+20*ρ-8*16= 8
   · rw[e8]
     have par:a%2=0:=by clear * - e8 az;omega
     rw[par]
     obtain ⟨v,hv⟩:2∣ρ-0:=by clear * - e8;omega
     have er:ρ=2*v+0:=by omega
     clear hv;subst ρ
     have ea:a=16-5*v+1:=by clear * - e8;omega
     clear * - ha mh pol tt ea par sz rz
     subst a;grind -ring (liaSteps:=4000)
   have hD:12≤8*a+20*ρ-8*16:=by clear * - big e4 e8;omega
   clear * - hD ha mh pol;omega
 have hg:32≤τ:=by omega
 by_cases foo:τ=32
 · subst τ;grind -ring (liaSteps:=4000)
 have hg2:48≤τ:=by omega
 clear * - hg2 ha mh pol big;omega
theorem cert14 {h:ℤ} {l:ℕ} (level:h=16) (jl:3≤l∧l≤4):
 Check ⟨481228,212715,-62539,430379,-156756,240017,0⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c14_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c14_1 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c14_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c14_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c14_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay14 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:3≤l∧l≤4):
 Rate.paid (low false) 3999122 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert14 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
