import ProximityPrize.SubmissionBinaryLower.BetaPolar63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c1_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 872902*(a%2)≤400211*(8*a+20*ρ-8*τ)+997766*H-199454*a+157339*y-802932*τ+1372954*max 0 (τ-4)+6872758+69876*i+293490*m:=by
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
 · by_cases eq:8*a+20*ρ-8*τ= -12
   · clear * - ha tt hn mn mh eq pol az sz hrz h4 dv;omega
   have big:-8≤8*a+20*ρ-8*τ:=by clear * - d eq;omega
   by_cases e8:8*a+20*ρ-8*τ= -8
   · clear * - ha tt hn mn mh e8 pol az sz hrz h4 dv;omega
   have b4:-4≤8*a+20*ρ-8*τ:=by clear * - big e8;omega
   by_cases e4:8*a+20*ρ-8*τ= -4
   ·clear * - ha tt hn mn mh e4 pol az sz hrz h4 dv;omega
   have ge:0≤8*a+20*ρ-8*τ:=by clear * - b4 e4;omega
   clear * - ha tt hn mn mh ge pol az sz hrz h4 dv;omega
theorem c1_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 872902*(a%2)≤400211*(8*a+20*ρ-8*τ)+997766*H-199454*a+157339*y-802932*τ+1372954*max 0 (τ-4)+3373011+69876*i+293490*m:=by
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
     have hD:8*a+20*ρ≤0:=by clear * - ha hn mn mh d pol hmod no tt az sz hrz;omega
     clear * - ha tt hn mn mh h4 h8 d hD pol az sz hrz no;omega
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
       have cut:8*a+20*ρ-32≤7:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod no;linarith)
       have hD:8*a+20*ρ-32≤0:=by
        by_contra! excess
        have w:8*a+20*ρ-32=4:=by clear * - cut excess;omega
        rcases pol with pol|pol <;> (clear * - ha hn mn mh pol w no tt az sz hrz;omega)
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
   have hD:8*a+20*ρ-8*τ≤0:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol h8t hmod no tt az sz hrz;omega)
   have d40:8*a+20*ρ-8*τ= -4∨8*a+20*ρ-8*τ=0:=by clear * - d hrd hD;omega
   by_cases ha2:2≤a
   · by_cases hH1:1≤H
     · have hi1:=hp ha2 hH1
       rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol hi1 h8t dv az sz hrz no;omega)
     · rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha2 hH1 h8t dv az sz hrz no;omega)
   · rcases d40 with hD|hD <;> rcases pol with pol|pol <;> (clear * - ha tt hn mn mh hD pol ha2 h8t dv az sz hrz no;omega)
theorem c1_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 872902*(a%2)+(if 1≤a then 124143 else 0)≤400211*(8*a+20*ρ-8*τ)+997766*H-199454*a+157339*y-802932*τ+1372954*max 0 (τ-4)+69876*i+293490*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 have hif:(if 1≤a then (124143:ℤ) else 0)≤124143:=by split_ifs <;> omega
 by_cases hτ0:τ=0
 · subst τ;simp at hy pol pos ⊢;subst y
   by_cases h0:8*a+20*ρ=0
   · have ha0:=pos h0;clear * - ha tt hn mn mh h0 ha0 az sz hrz;omega
   · by_contra! no
     have hD:8*a+20*ρ≤3:=by clear * - ha hn mn mh d pol hmod hif no tt az sz hrz;omega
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
         have strong:=s.double63 (by decide)
         have hD:8*a+20*ρ-32≤11:=by rcases pol with pol|pol <;> (clear * - ha hn mn mh d pol hmod hif h0 h4m h8m strong no tt az sz hrz;omega)
         clear * - d h0 h4m h8m hD;omega
 have h8t:8≤τ:=by clear * - h4 hτ4 dv;omega
 by_cases h0:8*a+20*ρ-8*τ=0
 · have hH:=(pos h0).1 (by omega)
   by_cases ha1:1≤a
   · have hi1:=pay ha1 (by omega) h8t;clear * - ha tt hn mn mh h0 hH ha1 hi1 h8t dv az sz hrz;omega
   · clear * - ha tt hn mn mh h0 hH ha1 h8t dv az sz hrz;omega
 · by_contra! no
   have hD:8*a+20*ρ-8*τ≤7:=by
    have strong:=s.double63 (by omega)
    rcases strong with pol1|pol1|pol1 <;> linarith only [ha,hn,mn,mh,d,pol1,h8t,hmod,hif,no]
   have d4:8*a+20*ρ-8*τ=4:=by clear * - d h0 hD;omega
   by_cases ha1:1≤a
   · by_cases hH1:1≤H
     · have hi1:=pay ha1 hH1 h8t;rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol hi1 h8t dv az sz hrz no;omega)
     · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha1 hH1 h8t dv az sz hrz no;omega)
   · rcases pol with pol|pol <;> (clear * - ha tt hn mn mh d4 pol ha1 h8t dv az sz hrz no;omega)
theorem c1_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 872902*(a%2)≤400211*(8*a+20*ρ-8*τ)+997766*H-199454*a+157339*y-802932*τ+1372954*max 0 (τ-4)-3992945:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 by_cases hτ0:τ=0
 · subst τ;simp at hy ⊢;subst y;clear * - ha hn mn mh d sim;omega
 have h4:4≤τ:=by clear * - ht dv hτ0;omega
 rw[ite_eq_left (by omega:0<τ)] at hy;rw[max_eq_right (by omega:0≤τ-4)];subst y
 by_cases hτ4:τ=4
 · subst τ
   by_cases h16:8*a+20*ρ-32=16
   · have hH:=tr rfl h16;clear * - ha hn mn mh d sim h16 hH tt;omega
   · clear * - ha hn mn mh d sim h16 tt;omega
 · clear * - ha hn mn mh d sim h4 hτ4 dv;omega
theorem c1_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 872902*(a%2)≤400211*(8*a+20*ρ-8*τ)+997766*H-199454*a+157339*y-802932*τ+1372954*max 0 (τ-4):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hmod:a%2≤1:=by omega
 by_cases hτ0:τ=0
 · subst τ;simp at ⊢
   by_contra! no
   have hD:8*a+20*ρ≤4:=by rcases pol with pol|pol <;> (clear * - ha mh yl yh d pol hmod no tt az sz hrz;omega)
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
   · by_cases hτ4:τ=4
     · subst τ;have ha4:4≤a:=by clear * - ha h0 ao;omega
       have ban:= (s.extra rfl).2.2.2.1 h0
       have ne:a≠H:=fun eq=>ban eq (by omega) (by omega) (by decide) (by omega)
       clear * - ha4 mh h0 hH ao ne;omega
     have h8:8≤τ:=by clear * - h4 hτ4 dv;omega
     by_cases big:20≤τ
     · clear * - ha big ao h0 hH;omega
     have htau:τ=8∨τ=12∨τ=16:=by clear * - h8 big dv;omega
     rcases htau with rfl|rfl|rfl <;> (clear * - ha mh h0 hH ao tt az sz hrz;omega)
 · by_contra! no
   have cut:8*a+20*ρ-8*τ≤23:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no;linarith)
   have hD:8*a+20*ρ-8*τ≤11:=by
    by_contra! excess
    have branch:8*a+20*ρ-8*τ=12∨8*a+20*ρ-8*τ=16∨8*a+20*ρ-8*τ=20:=by clear * - cut excess;omega
    have top:τ≤7:=by rcases pol with pol|pol <;> (clear * - ha mh pol h4 hmod no excess;linarith)
    have four:τ=4:=by clear * - h4 dv top;omega
    subst τ
    rcases branch with w|w|w <;> rcases pol with pol|pol <;> (clear * - ha mh pol w no tt az sz hrz;omega)
   have d48:8*a+20*ρ-8*τ=4∨8*a+20*ρ-8*τ=8:=by clear * - d h0 hD;omega
   have hτhi:τ≤28:=by rcases pol with pol|pol <;> (clear * - ha mh d pol h4 hmod no d48;rcases d48 with hd|hd <;> linarith)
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
theorem cert1 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 Check ⟨400211,997766,-199454,157339,-802932,1372954,0⟩ (low true) h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c1_0 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_1 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_2 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_3 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c1_4 row dw jl;simp[low,Rate.pen,Rate.node,Mix.eval];omega
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid (low true) 4004610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert1 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
