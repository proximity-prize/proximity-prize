import ProximityPrize.SubmissionBinaryLower.BetaRate60n9
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000
section
theorem c0_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤451625*(8*a+20*ρ-8*τ)+582343*H-195343*a+326042*y-386998*τ+483748*max 0 (τ-4)+7035680+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol ⊢;subst y;clear * - ha tt hn mn mh d pol az sz hrz;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 rcases pol with ⟨h0,_⟩|⟨_,pol|pol⟩
 · omega
 · clear * - ha ht tt hn mn mh d pol az sz hrz h4 dv;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤ -10:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   have hH:H≤1:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   have hτ:τ≤14:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   have ha2:a≤2:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   have d12:8*a+20*ρ-8*τ= -12:=by clear * - d hD;omega
   have hτv:τ=4∨τ=8∨τ=12:=by clear * - h4 hτ dv;omega
   rcases hτv with rfl|rfl|rfl <;> (clear * - ha tt hn mn mh d12 hH ha2 az sz hrz no;omega)
theorem c0_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤451625*(8*a+20*ρ-8*τ)+582343*H-195343*a+326042*y-386998*τ+483748*max 0 (τ-4)+3471276+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have hit:=s.hit rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol pos first ⊢;subst y
   by_cases h4:8*a+20*ρ= -4
   · have f1:=first h4
     by_cases ha7:a=7
     · have h5:=f1 ha7;clear * - ha tt hn mn mh h4 ha7 h5 az sz hrz;omega
     · clear * - ha tt hn mn mh h4 ha7 pol az sz hrz;omega
   · have h8:8*a+20*ρ≠ -8:=pos
     by_contra! no
     have hD:8*a+20*ρ≤0:=by clear * - ha hn mn mh d pol hmod no;linarith
     have h0:8*a+20*ρ=0:=by clear * - d h4 h8 hD;omega
     clear * - ha tt hn mn mh h0 pol az sz hrz no;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)]
 have hp : 2 ≤ a → 1 ≤ H → 1 ≤ i := fun ha2 hH1 => pay ha2 hH1 h4
 rcases pol with ⟨h0,_⟩|⟨_,pol⟩
 · omega
 by_cases hτ4:τ=4
 · subst τ;subst y
   by_cases h8:8*a+20*ρ-32= -8
   · have hH:=(pos h8).2
     by_cases ha2:2≤a
     · have hi1:=hp ha2 (by omega)
       by_cases ha3:a=3
       · by_cases hρ0:ρ=0
         · by_cases hH4:H=4
           · have hm1:=hit rfl ha3 hρ0 hH4 jl.1 jl.2
             clear * - ha tt hn mn mh h8 hH hi1 hm1 az sz hrz;omega
           · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 hρ0 hH4 az sz hrz;omega
         · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 hρ0 az sz hrz;omega
       · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 az sz hrz;omega
     · clear * - ha tt hn mn mh h8 hH ha2 az sz hrz;omega
   · by_cases h4m:8*a+20*ρ-32= -4
     · have f1:=(first h4m).2 rfl
       by_cases ha1:a=1
       · have hH1:=f1 ha1;clear * - ha tt hn mn mh h4m ha1 hH1 az sz hrz;omega
       · by_cases ha2:2≤a
         · by_cases hH1:1≤H
           · have hi1:=hp ha2 hH1;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 pol hi1 az sz hrz;omega)
           · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 ha2 hH1 pol az sz hrz;omega)
         · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 ha2 pol az sz hrz;omega)
     · by_contra! no
       have hD:8*a+20*ρ-32≤ -2:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod no;linarith)
       clear * - d h8 h4m hD;omega
 have h8t:8≤τ:=by clear * - h4 hτ4 dv;omega
 subst y
 by_cases hrd:8*a+20*ρ-8*τ= -8
 · have hH:=(pos hrd).2
   have b:=s.hard (by omega) h8t (Or.inl ⟨rfl,hrd⟩)
   have par:=b.par (by omega);have odd:=b.odd (by omega);unfold root1 at odd
   by_cases ha2:2≤a
   · have hi1:=hp ha2 (by omega);clear * - ha tt hn mn mh hrd hH ha2 hi1 h8t dv az sz hrz;omega
   · by_cases hn1:t+(a+1+ρ-2*τ)<0
     · have p1:=par hn1
       by_cases hn2:t+(a+1+ρ-2*τ+t)/2<0
       · have p2:=odd hn2;clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz p1 p2;omega
       · clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz p1 hn2;omega
     · clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz hn1;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤ -2:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol h8t hmod no;linarith)
   have d4:8*a+20*ρ-8*τ= -4:=by clear * - d hrd hD;omega
   by_cases ha2:2≤a
   · by_cases hH1:1≤H
     · have hi1:=hp ha2 hH1;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol hi1 h8t dv az sz hrz no;omega)
     · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha2 hH1 h8t dv az sz hrz no;omega)
   · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha2 h8t dv az sz hrz no;omega)
theorem c0_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)+(if 1≤a then 90388 else 0)≤451625*(8*a+20*ρ-8*τ)+582343*H-195343*a+326042*y-386998*τ+483748*max 0 (τ-4)+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 have hif:(if 1≤a then (90388:ℤ) else 0)≤90388:=by split_ifs <;> omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol pos ⊢;subst y
   by_cases h0:8*a+20*ρ=0
   · have ha0:=pos h0;clear * - ha tt hn mn mh h0 ha0 az sz hrz;omega
   · by_contra! no
     have hD:8*a+20*ρ≤3:=by clear * - ha hn mn mh d pol hmod hif no;linarith
     clear * - d h0 hD;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 rcases pol with ⟨h0,_⟩|⟨_,pol⟩
 · omega
 by_cases hτ4:τ=4
 · subst τ
   by_cases h0:8*a+20*ρ-32=0
   · have hH:=(pos h0).1 (by omega);have hn4:=no4 h0 rfl
     clear * - ha tt hn mn mh h0 hH hn4 az sz hrz;omega
   · by_cases h4m:8*a+20*ρ-32=4
     · by_cases ao:a%2=1
       · have hH1:=mi rfl h4m ao;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ao hH1 pol az sz hrz;omega)
       · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ao pol az sz hrz;omega)
     · by_cases h8m:8*a+20*ρ-32=8
       · by_cases hρ0:ρ=0
         · have hHn0:=tr (Or.inr rfl) hρ0 h8m;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h8m hρ0 hHn0 pol az sz hrz;omega)
         · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d pol h0 h4m h8m hρ0 az sz hrz;omega)
       · by_contra! no
         have hD:8*a+20*ρ-32≤8:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod hif no;linarith)
         clear * - d h0 h4m h8m hD;omega
 have h8t:8≤τ:=by clear * - h4 hτ4 dv;omega
 by_cases h0:8*a+20*ρ-8*τ=0
 · have hH:=(pos h0).1 (by omega)
   by_cases ha1:1≤a
   · have hi1:=pay ha1 (by omega) h8t;clear * - ha tt hn mn mh h0 hH ha1 hi1 h8t dv az sz hrz;omega
   · clear * - ha tt hn mn mh h0 hH ha1 h8t dv az sz hrz;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤8:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol h8t hmod hif no;linarith)
   have d48:8*a+20*ρ-8*τ=4∨8*a+20*ρ-8*τ=8:=by clear * - d h0 hD;omega
   by_cases ha1:1≤a
   · by_cases hH1:1≤H
     · have hi1:=pay ha1 hH1 h8t
       rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol hi1 h8t dv az sz hrz no;omega)
     · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha1 hH1 h8t dv az sz hrz no;omega)
   · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha1 h8t dv az sz hrz no;omega)
theorem c0_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (_jl:3≤ l∧l≤4):
 838492*(a%2)≤451625*(8*a+20*ρ-8*τ)+582343*H-195343*a+326042*y-386998*τ+483748*max 0 (τ-4)-3636904+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 by_cases hτ0:τ=0
 · subst τ;simp at hy ⊢;subst y;clear * - ha hn mn mh d sim;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 by_cases hτ4:τ=4
 · subst τ
   by_cases h16:8*a+20*ρ-32=16
   · have hH:=tr rfl h16;clear * - ha hn mn mh d sim h16 hH;omega
   · clear * - ha hn mn mh d sim h16;omega
 · clear * - ha hn mn mh d sim h4 hτ4 dv;omega
theorem c0_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤451625*(8*a+20*ρ-8*τ)+582343*H-195343*a+326042*y-386998*τ+483748*max 0 (τ-4):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at ⊢
   by_contra! no
   have hD:8*a+20*ρ≤4:=by rcases pol with pol|pol <;> (clear * - ha mh yl yh d pol hmod no;linarith)
   have d04:8*a+20*ρ=0∨8*a+20*ρ=4:=by clear * - d hD;omega
   rcases d04 with hD0|hD4
   · by_cases ao:a%2=1
     · have h1:=do0 rfl ao;clear * - hD0 h1;omega
     · rcases pol with pol|pol <;> (clear * - ha mh yl yh hD0 pol ao tt az sz hrz no;omega)
   · rcases pol with pol|pol <;> (clear * - ha mh yl yh hD4 pol tt az sz hrz no;omega)
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 have y0:y=0:=yu (by omega);rw[max_eq_right (by omega:0≤τ-4)];subst y0
 by_cases h0:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,hodd⟩:=pos (by omega) h0
   by_cases ao:a%2=1
   · have ⟨hr,htau⟩:=hodd ao;clear * - ha mh h0 hH hr htau h4 dv tt az sz hrz;omega
   · clear * - ha mh h0 hH ao h4 dv tt az sz hrz;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤9:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no;linarith)
   have d48:8*a+20*ρ-8*τ=4∨8*a+20*ρ-8*τ=8:=by clear * - d h0 hD;omega
   have hτhi:τ≤28:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no;linarith)
   by_cases hτ4:τ=4
   · subst τ
     by_cases ha2:a=2
     · by_cases hρ1:ρ=1
       · clear * - ha2 hρ1 az;omega
       · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol ha2 hρ1 tt az sz hrz no;omega)
     · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol ha2 tt az sz hrz no;omega)
   · have h8:8≤τ:=by clear * - h4 hτ4 dv;omega
     have hτv:τ=8∨τ=12∨τ=16∨τ=20∨τ=24∨τ=28:=by clear * - h8 hτhi dv;omega
     rcases hτv with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol tt az sz hrz no;omega)
end
section
theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤ l∧l≤4):
 Check ⟨451625,582343,-195343,326042,-386998,483748,0⟩ (low true) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c0_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c0_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c0_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c0_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c0_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤ l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid (low true) 3999746 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c1_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤420108*(8*a+20*ρ-8*τ)+639136*H+269239*y-639125*τ+923035*max 0 (τ-4)+7035680+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol ⊢;subst y;clear * - ha tt hn mn mh d pol az sz hrz;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 rcases pol with ⟨h0,_⟩|⟨_,pol|pol⟩
 · omega
 · clear * - ha ht tt hn mn mh d pol az sz hrz h4 dv;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤ -8:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   have d128:8*a+20*ρ-8*τ= -12∨8*a+20*ρ-8*τ= -8:=by clear * - d hD;omega
   have hτ:τ≤10:=by clear * - ha ht hn mn mh d pol h4 hmod no;linarith
   rcases d128 with hD|hD <;> (clear * - ha ht tt hn mn mh hD pol hτ az sz hrz h4 dv no;omega)
theorem c1_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤420108*(8*a+20*ρ-8*τ)+639136*H+269239*y-639125*τ+923035*max 0 (τ-4)+3471276+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have hit:=s.hit rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol pos first ⊢;subst y
   by_cases h4:8*a+20*ρ= -4
   · have f1:=first h4
     by_cases ha7:a=7
     · have h5:=f1 ha7;clear * - ha tt hn mn mh h4 ha7 h5 az sz hrz;omega
     · clear * - ha tt hn mn mh h4 ha7 pol az sz hrz;omega
   · have h8:8*a+20*ρ≠ -8:=pos
     by_contra! no
     have hD:8*a+20*ρ≤ -5:=by clear * - ha hn mn mh d pol hmod no;linarith
     clear * - d h8 hD;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)]
 have hp : 2 ≤ a → 1 ≤ H → 1 ≤ i := fun ha2 hH1 => pay ha2 hH1 h4
 rcases pol with ⟨h0,_⟩|⟨_,pol⟩
 · omega
 by_cases hτ4:τ=4
 · subst τ;subst y
   by_cases h8:8*a+20*ρ-32= -8
   · have hH:=(pos h8).2
     by_cases ha2:2≤a
     · have hi1:=hp ha2 (by omega)
       by_cases ha3:a=3
       · by_cases hρ0:ρ=0
         · by_cases hH4:H=4
           · have hm1:=hit rfl ha3 hρ0 hH4 jl.1 jl.2
             clear * - ha tt hn mn mh h8 hH hi1 hm1 az sz hrz;omega
           · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 hρ0 hH4 az sz hrz;omega
         · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 hρ0 az sz hrz;omega
       · clear * - ha tt hn mn mh h8 hH ha2 hi1 ha3 az sz hrz;omega
     · clear * - ha tt hn mn mh h8 hH ha2 az sz hrz;omega
   · by_cases h4m:8*a+20*ρ-32= -4
     · have f1:=(first h4m).2 rfl
       by_cases ha1:a=1
       · have hH1:=f1 ha1;clear * - ha tt hn mn mh h4m ha1 hH1 az sz hrz;omega
       · by_cases ha2:2≤a
         · by_cases hH1:1≤H
           · have hi1:=hp ha2 hH1;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 pol hi1 az sz hrz;omega)
           · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 ha2 hH1 pol az sz hrz;omega)
         · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ha1 ha2 pol az sz hrz;omega)
     · by_contra! no
       have hD:8*a+20*ρ-32≤0:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod no;linarith)
       have d0:8*a+20*ρ-32=0:=by clear * - d h8 h4m hD;omega
       by_cases ha2:2≤a
       · by_cases hH1:1≤H
         · have hi1:=hp ha2 hH1;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d0 pol hi1 az sz hrz no;omega)
         · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d0 pol ha2 hH1 az sz hrz no;omega)
       · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d0 pol ha2 az sz hrz no;omega)
 have h8t:8≤τ:=by clear * - h4 hτ4 dv;omega
 subst y
 by_cases hrd:8*a+20*ρ-8*τ= -8
 · have hH:=(pos hrd).2
   have b:=s.hard (by omega) h8t (Or.inl ⟨rfl,hrd⟩)
   have par:=b.par (by omega);have odd:=b.odd (by omega);unfold root1 at odd
   by_cases ha2:2≤a
   · have hi1:=hp ha2 (by omega);clear * - ha tt hn mn mh hrd hH ha2 hi1 h8t dv az sz hrz;omega
   · by_cases hn1:t+(a+1+ρ-2*τ)<0
     · have p1:=par hn1
       by_cases hn2:t+(a+1+ρ-2*τ+t)/2<0
       · have p2:=odd hn2;clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz p1 p2;omega
       · clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz p1 hn2;omega
     · clear * - ha tt hn mn mh hrd hH ha2 h8t dv az sz hrz hn1;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤0:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol h8t hmod no;linarith)
   have d40:8*a+20*ρ-8*τ= -4∨8*a+20*ρ-8*τ=0:=by clear * - d hrd hD;omega
   by_cases ha2:2≤a
   · by_cases hH1:1≤H
     · have hi1:=hp ha2 hH1
       rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol hi1 h8t dv az sz hrz no;omega)
     · rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha2 hH1 h8t dv az sz hrz no;omega)
   · rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha2 h8t dv az sz hrz no;omega)
theorem c1_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)+(if 1≤a then 90388 else 0)≤420108*(8*a+20*ρ-8*τ)+639136*H+269239*y-639125*τ+923035*max 0 (τ-4)+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 have hif:(if 1≤a then (90388:ℤ) else 0)≤90388:=by split_ifs <;> omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol pos ⊢;subst y
   by_cases h0:8*a+20*ρ=0
   · have ha0:=pos h0;clear * - ha tt hn mn mh h0 ha0 az sz hrz;omega
   · by_contra! no
     have hD:8*a+20*ρ≤2:=by clear * - ha hn mn mh d pol hmod hif no;linarith
     clear * - d h0 hD;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 rcases pol with ⟨h0,_⟩|⟨_,pol⟩
 · omega
 by_cases hτ4:τ=4
 · subst τ
   by_cases h0:8*a+20*ρ-32=0
   · have hH:=(pos h0).1 (by omega);have hn4:=no4 h0 rfl
     clear * - ha tt hn mn mh h0 hH hn4 az sz hrz;omega
   · by_cases h4m:8*a+20*ρ-32=4
     · by_cases ao:a%2=1
       · have hH1:=mi rfl h4m ao;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ao hH1 pol az sz hrz;omega)
       · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh h4m ao pol az sz hrz;omega)
     · by_contra! no
       have hD:8*a+20*ρ-32≤7:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod hif no;linarith)
       clear * - d h0 h4m hD;omega
 have h8t:8≤τ:=by clear * - h4 hτ4 dv;omega
 by_cases h0:8*a+20*ρ-8*τ=0
 · have hH:=(pos h0).1 (by omega)
   by_cases ha1:1≤a
   · have hi1:=pay ha1 (by omega) h8t;clear * - ha tt hn mn mh h0 hH ha1 hi1 h8t dv az sz hrz;omega
   · clear * - ha tt hn mn mh h0 hH ha1 h8t dv az sz hrz;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤7:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol h8t hmod hif no;linarith)
   have d4:8*a+20*ρ-8*τ=4:=by clear * - d h0 hD;omega
   by_cases ha1:1≤a
   · by_cases hH1:1≤H
     · have hi1:=pay ha1 hH1 h8t;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol hi1 h8t dv az sz hrz no;omega)
     · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha1 hH1 h8t dv az sz hrz no;omega)
   · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha1 h8t dv az sz hrz no;omega)
theorem c1_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (_jl:3≤ l∧l≤4):
 838492*(a%2)≤420108*(8*a+20*ρ-8*τ)+639136*H+269239*y-639125*τ+923035*max 0 (τ-4)-3636904+75730*i+383102*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 by_cases hτ0:τ=0
 · subst τ;simp at hy ⊢;subst y;clear * - ha hn mn mh d sim;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 by_cases hτ4:τ=4
 · subst τ
   by_cases h16:8*a+20*ρ-32=16
   · have hH:=tr rfl h16;clear * - ha hn mn mh d sim h16 hH;omega
   · clear * - ha hn mn mh d sim h16;omega
 · clear * - ha hn mn mh d sim h4 hτ4 dv;omega
theorem c1_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 838492*(a%2)≤420108*(8*a+20*ρ-8*τ)+639136*H+269239*y-639125*τ+923035*max 0 (τ-4):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at ⊢
   by_contra! no
   have hD:8*a+20*ρ≤1:=by rcases pol with pol|pol <;> (clear * - ha mh yl yh d pol hmod no;linarith)
   have hD0:8*a+20*ρ=0:=by clear * - d hD;omega
   by_cases ao:a%2=1
   · have h1:=do0 rfl ao;clear * - hD0 h1;omega
   · rcases pol with pol|pol <;> (clear * - ha mh yl yh hD0 pol ao tt az sz hrz no;omega)
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 have y0:y=0:=yu (by omega);rw[max_eq_right (by omega:0≤τ-4)];subst y0
 by_cases h0:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,hodd⟩:=pos (by omega) h0
   by_cases ao:a%2=1
   · have ⟨hr,htau⟩:=hodd ao;clear * - ha mh h0 hH hr htau h4 dv tt az sz hrz;omega
   · by_cases hτ4:τ=4
     · subst τ;have ha4:4≤a:=by clear * - ha h0 ao;omega
       clear * - ha4 mh h0 hH ao;omega
     · have h8:8≤τ:=by clear * - h4 hτ4 dv;omega
       by_contra! no
       have a0:a%2=0:=by clear * - ao;omega
       rw[a0,h0] at no
       have hτhi:τ≤13:=by clear * - mh h8 no;linarith
       have hτv:τ=8∨τ=12:=by clear * - h8 hτhi dv;omega
       rcases hτv with rfl|rfl <;> (clear * - ha mh h0 hH ao tt az sz hrz no;omega)
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤8:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no;linarith)
   have d48:8*a+20*ρ-8*τ=4∨8*a+20*ρ-8*τ=8:=by clear * - d h0 hD;omega
   have hτhi:τ≤15:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no;linarith)
   by_cases hτ4:τ=4
   · subst τ
     by_cases ha2:a=2
     · by_cases hρ1:ρ=1
       · clear * - ha2 hρ1 az;omega
       · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol ha2 hρ1 tt az sz hrz no;omega)
     · rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol ha2 tt az sz hrz no;omega)
   · have h8:8≤τ:=by clear * - h4 hτ4 dv;omega
     have hτv:τ=8∨τ=12∨τ=16∨τ=20∨τ=24∨τ=28:=by clear * - h8 hτhi dv;omega
     rcases hτv with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases d48 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha mh hD pol tt az sz hrz no;omega)
end
section
theorem cert1 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤ l∧l≤4):
 Check ⟨420108,639136,0,269239,-639125,923035,0⟩ (low true) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c1_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤ l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid (low true) 3999746 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert1 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c10_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤460314*(8*a+20*ρ-8*τ)+547645*H-230157*a+347039*y-485097*τ+695648*max 0 (τ-4)+335221*φ+8602448:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring (liaSteps:=2500)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring (liaSteps:=2500)
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤460314*(8*a+20*ρ-8*τ)+547645*H-230157*a+347039*y-485097*τ+695648*max 0 (τ-4)+335221*φ+4300472:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
     subst a;clear * - ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
     · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
       · have bA':=bA hneg htz
         clear * - ha hi tt hh dv fa bA';omega
       · clear * - ha hi tt hh dv fa hneg htz;omega
     clear * - ha hi tt hh dv fa hneg
     by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hh dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv pl hy pol f1 de2
   by_cases small:τ=4
   · subst τ;omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring (liaSteps:=2500)
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤460314*(8*a+20*ρ-8*τ)+547645*H-230157*a+347039*y-485097*τ+695648*max 0 (τ-4)+335221*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring (liaSteps:=2500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     clear * - ha hi tt hpos dv fa bA;omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hpos dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hpos dv faz fsz fr bpar b2;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;have :=mi rfl de4;grind -ring (liaSteps:=2500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   rcases pol with ⟨h0,_⟩|⟨_,hle|hle⟩
   · omega
   · interval_cases l
     · have fa:=f.a rfl
       clear * - ha hi tt mh hle fa dv
       rcases (show τ-5*z-2=0∨τ-5*z-2=1∨τ-5*z-2=2∨τ-5*z-2=3∨τ-5*z-2=4 by omega) with hk|hk|hk|hk|hk <;>
         (rw[hk]; omega)
     · have faz:=f.az (by decide);have fs:=f.s rfl;clear * - ha hi tt mh hle faz fs dv;omega
     · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl;clear * - ha hi tt mh hle faz fsz fr dv;omega
   · interval_cases l
     · have fa:=f.a rfl
       have hφ : -1 ≤ φ := by omega
       clear * - ha hi tt mh hle hφ dv; omega
     · have faz:=f.az (by decide);have fs:=f.s rfl;clear * - ha hi tt mh hle faz fs dv;omega
     · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl;clear * - ha hi tt mh hle faz fsz fr dv;omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring (liaSteps:=2500)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring (liaSteps:=2500)
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤460314*(8*a+20*ρ-8*τ)+547645*H-230157*a+347039*y-485097*τ+695648*max 0 (τ-4)+335221*φ-4273580:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring (liaSteps:=2500)
theorem c10_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤460314*(8*a+20*ρ-8*τ)+547645*H-230157*a+347039*y-485097*τ+695648*max 0 (τ-4)+335221*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring (liaSteps:=2500)
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring (liaSteps:=2500)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring (liaSteps:=2500)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring (liaSteps:=2500)
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl;omega
end
section
theorem cert10 {h:ℤ} {l:ℕ} (level:h=4) (jl:l≤2):
 Check ⟨460314,547645,-230157,347039,-485097,695648,335221⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c10_0 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_1 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_2 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_3 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_4 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid cross 4158000 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c11_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 854896*(a%2)≤499603*(8*a+20*ρ-8*τ)+25775*H-22599*a+492070*y+102965*φ+6898628+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c11_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 854896*(a%2)≤499603*(8*a+20*ρ-8*τ)+25775*H-22599*a+492070*y+102965*φ+3393016+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd;have gt:0<τ:=(pos hard).1;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2;have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have tip:=b.tip (by omega)
  have pay2:=b.second jl;unfold root1 at pay2
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 pl sz weak ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  have t2:2≤t:=by clear * - minA shortH;omega
  by_cases ha2:2≤τ-10*v-1
  · have hi1:=pp ha2
    by_cases hq:(τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 ≤ -2
    · have hφ:=pay2 hq t2
      have hn1:t+(τ-10*v-1+1+4*v-2*τ)<0:=by clear * - hq;omega
      have hp1:=par hn1
      by_cases htip1:5≤τ-10*v-1
      · by_cases htip2:3*(τ-10*v-1)≥2*t+3
        · by_cases htip3:τ-10*v-1+1+4*v-2*τ≤ -5
          · have hm1:=tip htip1 htip2 htip3;clear * - lo dv shortH hn mn minA hi1 hφ hq hp1 hm1 pl sz weak;omega
          · clear * - lo dv shortH hn mn minA hi1 hφ hq hp1 htip3 pl sz weak;omega
        · by_contra! no
          have hφl:4*φ≥ -(τ-10*v-1+1+4*v-2*τ+t)-2:=by clear * - hφ;omega
          have hql:τ-10*v-1+1+4*v-2*τ+t≤ -3:=by clear * - hq;omega
          have htip2':3*(τ-10*v-1)≤2*t+2:=by clear * - htip2;omega
          have hτhi:τ≤63:=by clear * - lo shortH hn mn minA htip1 hi1 hφl hql htip2' no;linarith
          have hτ32:τ=32:=by clear * - lo dv hτhi;omega
          subst τ
          have hv:v=1∨v=2:=by clear * - shortH htip1 htip2 hq;omega
          rcases hv with rfl|rfl <;> (clear * - shortH hn mn minA htip1 hi1 hφ hq hp1 htip2 pl sz weak no;omega)
      · clear * - lo dv shortH hn mn minA hi1 hφ hq hp1 htip1 pl sz weak;omega
    · have ht3:3≤t:=by clear * - ha2 shortH;omega
      by_cases hst:3≤t+(τ-10*v-1+1+4*v-2*τ)
      · have hm1:=st ha2 ht3 hst;clear * - lo dv shortH hn mn minA hi1 hm1 hq pl sz weak;omega
      · by_cases htip1:5≤τ-10*v-1
        · by_cases htip2:3*(τ-10*v-1)≥2*t+3
          · by_cases htip3:τ-10*v-1+1+4*v-2*τ≤ -5
            · have hm1:=tip htip1 htip2 htip3;clear * - lo dv shortH hn mn minA ha2 hi1 hm1 hq pl sz weak;omega
            · clear * - lo dv shortH hn mn minA ha2 hi1 hst hq htip1 htip2 htip3 pl sz weak;omega
          · by_contra! no
            have hτhi:τ≤48:=by clear * - lo shortH hn mn minA htip1 hi1 hst hq htip2 weak no;omega
            have hτ32:τ=32:=by clear * - lo dv hτhi;omega
            subst τ
            by_cases hn1:t+(32-10*v-1+1+4*v-2*32)<0
            · have hp1:=par hn1;clear * - shortH hn mn minA ha2 hi1 hst hq htip1 htip2 hn1 hp1 pl sz weak no;omega
            · have hv:v=1∨v=2:=by clear * - shortH htip1 htip2 hq hst;omega
              rcases hv with rfl|rfl <;> (clear * - shortH hn mn minA ha2 hi1 hst hq htip1 htip2 hn1 pl sz weak no;omega)
        · by_cases hn1:t+(τ-10*v-1+1+4*v-2*τ)<0
          · have hp1:=par hn1;clear * - lo dv shortH hn mn minA ha2 hi1 hst hq htip1 hn1 hp1 pl sz weak;omega
          · clear * - lo dv shortH hn mn minA ha2 hi1 hst hq htip1 hn1 pl sz weak;omega
  · by_cases hq:(τ - 10 * v - 1 + 1 + 4 * v - 2 * τ + t) / 2 ≤ -2
    · have hφ:=pay2 hq t2;clear * - lo dv shortH hn mn minA ha2 hφ pl sz weak;omega
    · clear * - lo dv shortH hn mn minA ha2 hq pl sz weak;omega
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak;omega
theorem c11_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 854896*(a%2)+(if 1≤a then 109916 else 0)≤499603*(8*a+20*ρ-8*τ)+25775*H-22599*a+492070*y+102965*φ+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt;have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega);have st:=b.stand (by omega);have deep:2≤ρ→a+5≤H:=by clear * - ha hi hy hard bound tt par st;omega
  have tip:=b.tip (by omega);have pay2:=b.second jl;unfold root1 at pay2
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st deep tip pay2 pl sz weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c11_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 854896*(a%2)≤499603*(8*a+20*ρ-8*τ)+25775*H-22599*a+492070*y+102965*φ-3556836+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 grind -ring (liaSteps:=2500)
theorem c11_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 854896*(a%2)≤499603*(8*a+20*ρ-8*τ)+25775*H-22599*a+492070*y+102965*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   have pay0:H=a→0≤φ:=by clear * - pl tt alt y0 zero dv;omega
   clear * - ha ht y0 alt small weak pay0 tt sz;omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert11_32 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=2):
 Check ⟨499603,25775,-22599,492070,0,0,102965⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c11_32_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_32_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_32_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_32_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c11_32_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay11_32 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=2):
 Rate.paid tall 3989085 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert11_32 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c12_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 838492*(a%2)≤499974*(8*a+20*ρ-8*τ)+98792*H-98584*a+464670*y+51*τ+19540*max 0 (τ-32)+1921*φ+7035680+151460*i+766204*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c12_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 838492*(a%2)≤499974*(8*a+20*ρ-8*τ)+98792*H-98584*a+464670*y+51*τ+19540*max 0 (τ-32)+1921*φ+3471276+151460*i+766204*m:=by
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
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-32)]
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip odd plus pay3 pl sz rz weak ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ;have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H;clear hard tt ao
  by_contra! no
  have hi:τ≤96:=by clear * - hn mn shortH minA no weak;omega
  have vals:τ=32∨τ=64∨τ=96:=by clear * - dv hi lo;omega
  rcases vals with rfl|rfl|rfl <;> grind -ring (liaSteps:=2500)
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · have f1:=first de2
   by_cases hτ0:τ=0
   · subst τ; simp at hy pol ⊢; subst y
     by_cases ha7:a=7
     · have h5:=f1.1 rfl ha7; clear * - ha hn mn mh h5 ha7 de2 weak; omega
     · clear * - ha hn mn mh pol ha7 de2 weak; omega
   · rw[ite_eq_left (by omega:0<τ)] at hy; subst y
     have h32:32≤τ:=by clear * - ht dv hτ0; omega
     rw[max_eq_right (by omega:0≤τ-32)]
     rcases pol with ⟨h0,_⟩|⟨_,pol|pol⟩
     · omega
     · clear * - ht ha hn mn mh pol h32 de2 weak; omega
     · clear * - ht ha hn mn mh pol h32 de2 weak; omega
 have low0:0≤8*a+20*ρ-8*τ:=by clear * - low de2; omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low0 mh pol;omega
 clear * - ht ha hn mn mh py low0 pol1 weak;omega
theorem c12_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 838492*(a%2)+(if 1≤a then 90388 else 0)≤499974*(8*a+20*ρ-8*τ)+98792*H-98584*a+464670*y+51*τ+19540*max 0 (τ-32)+1921*φ+151460*i+766204*m:=by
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
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y;have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[max_eq_right (by omega:0≤τ-32)]
  rw[hard,ao];rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st deep tip odd plus pay3 pl sz rz weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv;subst ρ;have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a;have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H;clear hard tt ao;grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c12_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 838492*(a%2)≤499974*(8*a+20*ρ-8*τ)+98792*H-98584*a+464670*y+51*τ+19540*max 0 (τ-32)+1921*φ-3636904+151460*i+766204*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 grind -ring (liaSteps:=2500)
theorem c12_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 838492*(a%2)≤499974*(8*a+20*ρ-8*τ)+98792*H-98584*a+464670*y+51*τ+19540*max 0 (τ-32)+1921*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   by_cases hτ0:τ=0
   · subst τ
     by_cases hH:H=a
     · subst H; by_cases ha0:a<10
       · have af:a=0:=by clear * - ha0 ha alt zero;omega
         clear * - af zero y0 tt pl;omega
       · clear * - ha0 ha y0 weak;omega
     · clear * - hH small ha y0 tt sz rz pl zero weak;omega
   · have h32:32≤τ:=by clear * - ht dv hτ0; omega
     rw[max_eq_right (by omega:0≤τ-32)]
     by_cases h32e:τ=32
     · subst τ; clear * - ha alt zero y0 small weak; omega
     · have h64:64≤τ:=by clear * - h32 h32e dv; omega
       clear * - ha h64 y0 small weak; omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert12_32 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=3):
 Check ⟨499974,98792,-98584,464670,51,19540,1921⟩ (low false) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c12_32_0 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_32_1 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_32_2 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_32_3 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_32_4 row dv jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay12_32 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=3):
 Rate.paid (low false) 3999746 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert12_32 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c12_64_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 854896*(a%2)≤499221*(8*a+20*ρ-8*τ)+29596*H-23364*a+491433*y+260*τ+62210*φ+6898628+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring (liaSteps:=2500)
 grind -ring (liaSteps:=2500)
theorem c12_64_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 854896*(a%2)≤499221*(8*a+20*ρ-8*τ)+29596*H-23364*a+491433*y+260*τ+62210*φ+3393016+152900*i+750072*m:=by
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
              subst τ;have hp1:=par hn1;clear * - shortH hn mn minA ha2 htip1 hi1 hφ hq hs htip2 ho hp1 pl sz rz weak no;omega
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
              have hτhi:τ≤96:=by clear * - lo shortH hn mn minA htip1 hi1 hpl hst hq htip2 weak no;omega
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
 854896*(a%2)+(if 1≤a then 109916 else 0)≤499221*(8*a+20*ρ-8*τ)+29596*H-23364*a+491433*y+260*τ+62210*φ+152900*i+750072*m:=by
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
 854896*(a%2)≤499221*(8*a+20*ρ-8*τ)+29596*H-23364*a+491433*y+260*τ+62210*φ-3556836+152900*i+750072*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 grind -ring (liaSteps:=2500)
theorem c12_64_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3):
 854896*(a%2)≤499221*(8*a+20*ρ-8*τ)+29596*H-23364*a+491433*y+260*τ+62210*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega);have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   by_cases hτ0:τ=0
   · subst τ
     by_cases hH:H=a
     · subst H; by_cases ha0:a<10
       · have af:a=0:=by clear * - ha0 ha alt zero;omega
         clear * - af zero y0 tt pl;omega
       · clear * - ha0 ha y0 weak;omega
     · clear * - hH small ha y0 tt sz rz pl zero weak;omega
   · have h64:64≤τ:=by clear * - ht dv hτ0; omega
     by_cases ha10:a<10
     · have ha4:a=0∨a=2∨a=4∨a=6∨a=8:=by clear * - ha alt ha10; omega
       rcases ha4 with rfl|rfl|rfl|rfl|rfl
       · have h320:320≤τ:=by clear * - h64 dv zero; omega
         clear * - h320 y0 small weak; omega
       · have h192:192≤τ:=by clear * - h64 dv zero; omega
         clear * - h192 y0 small weak; omega
       · by_cases hH:H=4
         · subst H; have hφ:0≤φ:=by clear * - pl tt y0 zero dv; omega
           clear * - h64 y0 hφ; omega
         · clear * - hH h64 y0 small weak; omega
       · have h128:128≤τ:=by clear * - h64 dv zero; omega
         clear * - h128 y0 small weak; omega
       · clear * - h64 y0 small weak; omega
     · clear * - ha10 h64 y0 small weak; omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak;omega
end
section
theorem cert12_64 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 Check ⟨499221,29596,-23364,491433,260,0,62210⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=c12_64_0 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_1 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_2 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_3 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c12_64_4 row dw jl;simp[tall,Rate.pen,Rate.node,Mix.eval];omega
theorem pay12_64 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid tall 3989085 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert12_64 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
