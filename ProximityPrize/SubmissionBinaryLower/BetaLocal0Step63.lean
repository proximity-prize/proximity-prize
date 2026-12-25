import ProximityPrize.SubmissionBinaryLower.BetaOrders66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 6200000
theorem c0_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 888940*(a%2)≤300000*(8*a+20*ρ-8*τ)+1600000*H-1600000*τ+2000000*(if τ=8 then τ else max 0 (τ-4))+6741690+18426*i+48577*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · subst τ;grind -ring
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have hpol:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at hpol
 have cases:τ=4∨τ=12∨τ=16∨τ=20∨(τ=8∨24≤τ):=by clear * - h dv;omega
 rcases cases with rfl|rfl|rfl|rfl|large
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · clear * - large d hy1 mh hn mn;omega
theorem c0_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 888940*(a%2)≤300000*(8*a+20*ρ-8*τ)+1600000*H-1600000*τ+2000000*(if τ=8 then τ else max 0 (τ-4))+3296835+18426*i+48577*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · subst τ;grind -ring
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have hpol:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at hpol
 have cases:τ=4∨τ=12∨τ=16∨τ=20∨(τ=8∨24≤τ):=by clear * - h dv;omega
 have hp:=s.one rfl
 have hit:=s.hit rfl
 have pay:τ=4→a=3→ρ=0→H=4→1≤m:=fun h1 h2 h3 h4=>hit h1 h2 h3 h4 jl.1 jl.2
 have hard (hh:8≤τ) (e:8*a+20*ρ-8*τ= -8):
   t+(a+y+ρ-2*τ+t)/2<0→(t+(a+y+ρ-2*τ+t)/2)%4=0:=by
  have b:=s.hard (by omega) hh (Or.inl ⟨rfl,e⟩)
  exact b.odd (by omega)
 rcases cases with rfl|rfl|rfl|rfl|large
 · first | omega | grind -ring (liaSteps:=2200)
 · have hh:=hard (by decide)
   clear * - hh tt hpol ha mh hn mn d az sz hrz pos hy1
   first | omega | grind -ring (liaSteps:=1000)
 · have hh:=hard (by decide)
   clear * - hh tt hpol ha mh hn mn d az sz hrz pos hy1
   first | omega | grind -ring (liaSteps:=1000)
 · have dl:-4≤8*a+20*ρ-8*20 ∨ 1≤H:=by
    by_cases e:8*a+20*ρ-8*20= -8
    ·have hH:=(pos e).2;omega
    clear * - d e;omega
   clear * - dl tt mh hy1 d hn mn
   by_cases hzero:H = -1
   · have ev:a%2=0:=by omega
     omega
   omega
 · have dl:-4≤8*a+20*ρ-8*τ ∨ 1≤H:=by
    by_cases e:8*a+20*ρ-8*τ= -8
    ·have hH:=(pos e).2;omega
    clear * - d e;omega
   clear * - dl large d hy1 mh hn mn;omega
theorem c0_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 888940*(a%2)+(if 1≤a then 145530 else 0)≤300000*(8*a+20*ρ-8*τ)+1600000*H-1600000*τ+2000000*(if τ=8 then τ else max 0 (τ-4))+18426*i+48577*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · have h0:8*a+20*ρ-8*τ=0→a=0:=fun e=>(pos e).2 zero;subst τ;grind -ring
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have hpol:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at hpol
 have cases:τ=4∨τ=12∨τ=16∨τ=20∨(τ=8∨24≤τ):=by clear * - h dv;omega
 rcases cases with rfl|rfl|rfl|rfl|large
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · clear * - large d hy1 mh hn mn;omega
theorem c0_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 888940*(a%2)≤300000*(8*a+20*ρ-8*τ)+1600000*H-1600000*τ+2000000*(if τ=8 then τ else max 0 (τ-4))-3712289:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · subst τ;grind -ring
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have hpol:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at hpol
 have cases:τ=4∨τ=12∨τ=16∨τ=20∨(τ=8∨24≤τ):=by clear * - h dv;omega
 rcases cases with rfl|rfl|rfl|rfl|large
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · first | omega | grind -ring (liaSteps:=2200)
 · clear * - large d hy1 mh sim;omega
theorem c0_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 888940*(a%2)≤300000*(8*a+20*ρ-8*τ)+1600000*H-1600000*τ+2000000*(if τ=8 then τ else max 0 (τ-4)):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have sharp:=s.exterior66
 have noFour:=s.exteriorFour66
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · have odd:=do0 zero;subst τ;grind -ring
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=0:=yu (by omega)
 have cases:τ=4∨τ=12∨τ=16∨τ=20∨(τ=8∨24≤τ):=by clear * - h dv;omega
 obtain ⟨_,_,_,ext1,_,_⟩:=s.extra rfl
 have bound (e:8*a+20*ρ-8*τ=0) :=pos (by omega) e
 rcases cases with rfl|rfl|rfl|rfl|large
 · first | omega | grind -ring (liaSteps:=2200)
 · have hh (e:8*a+20*ρ-8*12=0) (eq:a=H):a<3:=by by_contra! ge; exact ext1 e eq (by omega) jl.2 (by decide) ge
   first | omega | grind -ring (liaSteps:=2200)
 · have hh (e:8*a+20*ρ-8*16=0) (eq:a=H):a<3:=by by_contra! ge; exact ext1 e eq (by omega) jl.2 (by decide) ge
   first | omega | grind -ring (liaSteps:=2200)
 · have hh (e:8*a+20*ρ-8*20=0) (eq:a=H):a<3:=by by_contra! ge; exact ext1 e eq (by omega) jl.2 (by decide) ge
   first | omega | grind -ring (liaSteps:=2200)
 · clear * - large d hy1 mh;omega
theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 Check65 ⟨300000,1600000,0,0,-1600000,2000000,0⟩ corrected65 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65 : max 0 (τ-4) ≤ excess65 4 τ := by
  unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c0_0 row dw jl;simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_1 row dw jl;simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_2 row dw jl;simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_3 row dw jl;simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_4 row dw jl;simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid corrected65 3999240 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
