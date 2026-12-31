import ProximityPrize.SubmissionBinaryLower.BPSplitDeep78
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
-- AG_BIN6_BETASITEDIET77_V1
section ProofsBetaLocal10Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
private theorem _deE0 {a ρ τ : ℤ} (h : 8*a+20*ρ-8*τ = 0) :
    ∃ z, ρ = 2*z ∧ a = τ-5*z := ⟨ρ/2, by omega, by omega⟩
private theorem _deE {a ρ τ k : ℤ} (h : 8*a+20*ρ-8*τ = 8*k) :
    ∃ z, ρ = 2*z ∧ a = τ-5*z+k := ⟨ρ/2, by omega, by omega⟩
private theorem _deO0 {a ρ τ : ℤ} (h : 8*a+20*ρ-8*τ = 4) :
    ∃ z, ρ = 2*z+1 ∧ a = τ-5*z-2 := ⟨(ρ-1)/2, by omega, by omega⟩
private theorem _deO {a ρ τ k : ℤ} (h : 8*a+20*ρ-8*τ = 8*k+4) :
    ∃ z, ρ = 2*z+1 ∧ a = τ-5*z+k-2 := ⟨(ρ-1)/2, by omega, by omega⟩
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem uAB0 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (lev:l=0) (dv:4∣τ)
 (lo:-12≤8*a+20*ρ-8*τ) (mh:-1≤H) (yl:0≤y) (yh:y≤1) (pl:-1≤φ):
 τ≤4 ∨ 2*τ-a-y-ρ-2≤2*φ:=by
 by_cases h:τ≤4
 ·exact .inl h
 right
 have big:8≤τ:=by omega
 have ha:=s.ha
 have tt:=s.intt
 have nt:0≤t:=by omega
 have bp:0≤ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha lo big tt mh yl yh
  lia
 have z:=(s.law64 (by omega) big).zero lev
 unfold fee64 at z
 clear * - pl nt bp z
 omega
theorem c10_0_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*max 0 (τ-4)+449822*φ+8990289:=by
 have e76:τ=4→a=0→H= -1→ρ=1→y=1→t=0→2≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl; lia
private theorem pairedNode78 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 (441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*(if τ=8 then τ else max 0 (τ-4))+449822*φ+4494195+242886*i) ∧
 (441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*(if τ=8 then τ else max 0 (τ-4))+414975*φ+4494195) ∧
 (441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ+4494195+242886*i) ∧
 (441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ+4494195):=by
 have first78:τ=4→a=3→H=4→ρ=0→y=1→t=4→3≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have second78:τ=4→a=1→H=2→ρ=1→y=1→t=2→False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.parity.1 (by decide)
  norm_num [zz] at v
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,neg,first,tr⟩:=s.o rfl
 have fl:=s.fl (by omega)
 have fp:=fl.a jl
 have pl:=(fl.pair68 (by omega)).1
 have pay:=s.one rfl
 have fee:=uAB0 s jl dv (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 generalize hd:8*a+20*ρ-8*τ=D at d pol neg first ⊢
 by_cases hi:8≤τ
 ·have y1:y=1:=hy.trans (if_pos (by omega))
  subst y
  have bound:a≤D+H+3 ∨ 4*a≤D+4*H+12:=by clear * - pol mh hi;omega
  have fw:=fee.resolve_left (by omega)
  have cut:32*τ-12*a-D-60≤40*φ:=by clear * - fw hd;omega
  have ev:τ=8 ∨ 12≤τ:=by clear * - hi dv;omega
  have common:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by split_ifs <;> omega
  by_cases pos:0≤D
  ·have bd:a≤D+H+3:=by clear * - bound pos;omega
   clear * - pos bd mh cut hi pl hn common
   generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at common ⊢
   lia
  by_cases minus:D= -8
  ·have ah:=(neg minus).2
   rw[minus] at cut ⊢
   clear * - ah ha hi cut hn common
   generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at common ⊢
   lia
  have eq:D= -4:=by clear * - hd d pos minus;omega
  rw[eq] at bound cut ⊢
  have ah:a≤H+1:=by clear * - tt bound hi ha mh;omega
  clear * - ah mh ha hi cut ev hn
  rcases ev with e|e
  ·rw[if_pos e];lia
  rw[if_neg (by omega:τ≠8),max_eq_right (by omega:0≤τ-4)]
  lia
 have small:τ=0∨τ=4:=by clear * - dv ht hi;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases small with rfl|rfl
 ·rw[if_neg (by decide)] at hy
  subst y
  have bd:a≤D+11:=by clear * - pol;omega
  have pos: -4≤D:=by clear * - d neg hd;omega
  by_cases big:8≤D
  ·clear * - big mh pl bd hn;lia
  by_cases minus:D= -4
  ·have lim:=(first minus).1 rfl
   have alt:a=2 ∨ a=7:=by clear * - minus hd bd ha;omega
   rw[minus]
   clear * - tt mh pl lim alt hn
   lia
  by_cases eq:D=0
  ·have alt:a≤5 ∨ a=10:=by clear * - eq hd bd;omega
   rw[eq]
   clear * - tt mh pl alt hn;lia
  have eq:D=4:=by clear * - pos minus eq hd big;omega
  have alt:a≤13:=by clear * - hd eq bd;omega
  rw[eq]
  clear * - mh pl alt hn;lia
 rw[if_pos (by decide)] at hy
 subst y
 have bd:a≤D ∨ 4*a≤D+4*H+12:=by clear * - pol;omega
 by_cases big:4≤D
 ·clear * - bd big mh pl hn;lia
 by_cases minus:D= -8
 ·have ah:=(neg minus).2
  have alt:a=3 ∨ 8≤a:=by clear * - minus hd ha;omega
  rw[minus]
  rcases alt with eq|ge
  ·have r:ρ=0:=by clear * - minus hd eq;omega
   have bonus:H=4→3≤φ:=fun h=>first78 rfl eq h r rfl (by omega)
   have even:0≤φ:=by clear * - fp eq r;omega
   have hp:=pay (by omega) (by omega) (by decide)
   clear * - bonus hp tt eq ah even;lia
  clear * - ah ge pl hn;lia
 by_cases z:D=0
 ·have alt:4≤a:=by clear * - hd ha z;omega
  rw[z] at bd ⊢
  clear * - bd alt pl hn;lia
 have eq:D= -4:=by clear * - hd d minus big z;omega
 rw[eq] at bd ⊢
 have alt:a=1 ∨ a=6 ∨ 11≤a:=by clear * - eq hd ha;omega
 have ah:a≤H+1:=by clear * - tt bd ha;omega
 rcases alt with eq1|eq6|ge
 ·have r:ρ=1:=by clear * - eq1 hd eq;omega
  have low:=(first eq).2 rfl eq1
  have h:H≠2:=fun hh=>second78 rfl eq1 hh r rfl (by omega)
  clear * - eq1 tt h low pl hn;lia
 ·have r:ρ= -1:=by clear * - eq6 hd eq;omega
  have even:0≤φ:=by clear * - eq6 r fp;omega
  have hp:=pay (by omega) (by omega) (by decide)
  clear * - even hp eq6 ah;lia
 clear * - ah ge pl hn;lia
theorem c10_1_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*(if τ=8 then τ else max 0 (τ-4))+449822*φ+4494195+242886*i:=(pairedNode78 s dv jl early).1
set_option maxHeartbeats 3000000 in
theorem c10_2_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*(if τ=8 then τ else max 0 (τ-4))+449822*φ+242886*i:=by
 have e76:τ=4→a=2→H= 3→ρ=1→y=1→t=3→3≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;lia
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;lia
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;lia
      ·clear * - hn mh dl hy sharp fee eb h3 h4 h5; lia
     ·by_cases h5:τ/4≤ 1
      ·by_cases h6:t≤ 0
       ·clear * - ha tt mh hy h2 h6;lia
       ·clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; lia
      ·clear * - ha ht dv hn tt mh dl hy sharp fee pl yl yh eb ez e8 h0 h3 h4 h5; lia
    ·by_cases h4:a/2≤ 1
     ·by_cases h5:H≤ 2
      ·by_cases h6:a/2≤ 0
       ·clear * - hn mh pl yh eb h2 h3 h6; lia
       ·by_cases h7:a≤ 2
        ·by_cases h8:t≤ 2
         ·have yn:y=1:=by clear * - hy h2;rw[hy,if_pos (by omega)]
          have ah:a=2∧H=1:=by clear * - tt mh yn h6 h7 h8;omega
          have sp:=sharp (by omega)
          clear * - hn ah yn sp eb pl h2
          rcases sp with h|h|h <;> omega
         ·clear * - tt yh h5 h7 h8;lia
        ·clear * - hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7; lia
      ·by_cases h6:ρ≤ 0
       ·clear * - dl h2 h4 h6;lia
       ·clear * - ha dv hn tt mh dl hy fp sharp fresh e76 yl yh pl eb h2 h3 h5 h6;by_cases z76:τ=4 <;> lia
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:τ/4≤ 1
       ·clear * - dv dl hy no4 h2 h4 h5 h6; lia
       ·clear * - ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6; omega
      ·clear * - hn mh dl pl fp sharp yh eb h1 h2 h4 h5; lia
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;lia
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;lia
     ·clear * - ht dv hn mh fp hy pol ez h2 h4; lia
   ·clear * - ha hn mh dl fp sharp yh eb h1 h2; lia
theorem c10_3_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*max 0 (τ-4)+449822*φ-4447079:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee76:=uAB0 s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 lia
private theorem outerPack78 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 ((441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*(if τ=8 then τ else max 0 (τ-4))+449822*φ) ∧
 (441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*(if τ=8 then τ else max 0 (τ-4))+414975*φ)) ∧
 ((441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ) ∧
 (441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ)):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,_,pol,_,_,_,_⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by subst l;decide)
 have pk:=fl.a jl
 have pl:-1≤φ:=by clear * - pk;omega
 have lo:a≤8*a+20*ρ-8*τ+3*y+H:=by clear * - d pol mh yl;omega
 by_cases high:8≤τ
 · have fee:=uAB0 s jl dv (by omega) (by omega) yl yh pl
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   have alt:3*a≤8*a+20*ρ-8*τ+3*H ∨ a+16*τ≤8*a+20*ρ-8*τ:=by clear * - ext mh d;omega
   clear * - high dv mh ha d lo fee pl alt
   by_cases e:τ=8
   ·rw[if_pos e]
    have paid:=fee.resolve_left (by omega)
    rcases alt with h|h
    ·clear * - h paid d e mh
     constructor <;> lia
    clear * - h e mh pl ha
    constructor <;> lia
   have next:12≤τ:=by omega
   rw[if_neg e]
   have paid:=fee.resolve_left (by omega)
   rcases alt with h|h
   ·clear * - h paid d next mh
    constructor <;> lia
   clear * - h next mh pl ha
   constructor <;> lia
 have ht0:τ=0 ∨ τ=4:=by clear * - high ht dv;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases ht0 with rfl|rfl
 · obtain ⟨ez,aq⟩ : (8*a+20*ρ-8*0=0→a=0) ∧ (8*a+20*ρ-8*0=4→a≤3∨8≤a):=by
    exact ⟨fun e=>(s.extra rfl).2.2.1 e rfl,by clear * - ha;omega⟩
   clear * - ez aq d mh ha yl yh tt lo pl pk pol
   by_cases sm:8*a+20*ρ-8*0<12
   ·by_cases z:8*a+20*ρ-8*0=0
    ·have az:=ez z
     have sz:y≤H ∧ -y≤φ:=by clear * - az z tt yl yh pk mh;omega
     rw[z,az]
     clear * - sz mh yl
     lia
    by_cases h4:8*a+20*ρ-8*0=4
    ·have alt:=aq h4
     rw[h4] at pol ⊢
     have bd:a≤2+H+y:=by clear * - alt tt pol mh yl yh;omega
     clear * - bd mh yl yh pl
     lia
    have h8:8*a+20*ρ-8*0=8:=by clear * - sm h4 z d;omega
    have alt:a≤6 ∨ a=11 ∨ 16≤a:=by clear * - h8;omega
    have bd:a≤6+H ∨ a=11 ∧ ρ= -4 ∧ y=1:=by clear * - mh alt h8 pol yh;omega
    rw[h8]
    clear * - bd mh yl yh pl pk
    lia
   clear * - sm mh ha yl yh lo pl
   lia
 have y0:=yu (by decide)
 subst y
 have two:=s.uAeF rfl
 have gain (a4:a=4) (r:ρ=0) (h:H=4):3≤φ:=(s.boost rfl rfl a4 r h (by omega)).1
 clear * - d mh ha tt pk pl ext two gain
 by_cases sm:8*a+20*ρ-8*4<12
 · have bound:4*a≤8*a+20*ρ-8*4+4*H:=by clear * - ext ha mh sm;omega
   clear ext
   by_cases eight:8*a+20*ρ-8*4=8
   ·have : a=0 ∨ 5≤a:=by clear * - eight ha;omega
    lia
   by_cases four:8*a+20*ρ-8*4=4
   ·have : a=2 ∨ 7≤a:=by clear * - four ha;omega
    have:=two four
    lia
   have zero:8*a+20*ρ-8*4=0:=by clear * - sm eight four d;omega
   have : a=4 ∨ 9≤a:=by clear * - zero ha;omega
   lia
 clear * - sm ha mh ext pl
 lia
theorem c10_4_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434437*(8*a+20*ρ-8*τ)+705405*H-180901*a+315099*y-861870*τ+904823*(if τ=8 then τ else max 0 (τ-4))+449822*φ:=(outerPack78 s dv jl).1.1
theorem cert10_u9 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik9 ⟨434437,705405,-180901,315099,-861870,904823,449822⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0_u9 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_1_u9 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_2_u9 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_3_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_4_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem c10_0_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*max 0 (τ-4)+414975*φ+8990289:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl; lia
theorem c10_1_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*(if τ=8 then τ else max 0 (τ-4))+414975*φ+4494195:=(pairedNode78 s dv jl early).2.1
set_option maxHeartbeats 3000000 in
theorem c10_2_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*(if τ=8 then τ else max 0 (τ-4))+414975*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;lia
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;lia
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;lia
      ·clear * - hn mh dl hy sharp fee eb h3 h4 h5; lia
     ·by_cases h5:τ/4≤ 1
      ·by_cases h6:t≤ 0
       ·clear * - ha tt mh hy h2 h6;lia
       ·clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; lia
      ·clear * - ha hn mh dl hy sharp fee yl eb h0 h3 h4 h5; lia
    ·by_cases h4:a/2≤ 1
     ·by_cases h5:H≤ 2
      ·by_cases h6:a/2≤ 0
       ·clear * - hn mh pl yh eb h2 h3 h6; lia
       ·by_cases h7:a≤ 2
        ·by_cases h8:t≤ 2
         ·clear * - hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8; lia
         ·clear * - tt yh h5 h7 h8;lia
        ·clear * - hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7; lia
      ·by_cases h6:ρ≤ 0
       ·clear * - dl h2 h4 h6;lia
       ·clear * - hn fp yh eb h2 h3 h5 h6; lia
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:τ/4≤ 1
       ·clear * - dv dl hy no4 h2 h4 h5 h6; lia
       ·clear * - ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6; omega
      ·clear * - hn mh dl pl fp sharp yh eb h1 h2 h4 h5; lia
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;lia
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;lia
     ·clear * - ht dv hn mh fp hy pol ez h2 h4; lia
   ·clear * - ha hn mh dl fp sharp yh eb h1 h2; lia
theorem c10_3_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*max 0 (τ-4)+414975*φ-4447079:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 lia
theorem c10_4_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤434424*(8*a+20*ρ-8*τ)+730433*H-205825*a+300674*y-820274*τ+916182*(if τ=8 then τ else max 0 (τ-4))+414975*φ:=(outerPack78 s dv jl).1.2
theorem cert10_uR {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik9 ⟨434424,730433,-205825,300674,-820274,916182,414975⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_1_uR row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_2_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_3_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_4_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U≤3*W-8):
 paid74 W n0 n1 v den E i m:=by
 apply paid74.pair
 · have data:=invoice _ _ (cert10_u9 level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (cert10_uR level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal10Step63

section ProofsBetaCross9a69
section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9a_0_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*max 0 (τ-4)+539295*φ+8990289:=by
 have e76:τ=4→a=0→H= -1→ρ=1→y=1→t=0→2≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee74:=uAB0 s j dv (by omega) (by omega) (by split_ifs at hy <;>omega) (by split_ifs at hy <;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - fee74 big ha ht mh hy pol pl; lia
set_option maxHeartbeats 3000000 in
theorem c9a_1_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ+4494195+242886*i:=(pairedNode78 s dv jl early).2.2.1
set_option maxHeartbeats 4000000 in
private theorem _b10m1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 (441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ+242886*i) ∧
 (441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ):=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0; constructor <;> lia
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2; constructor <;> lia
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5; constructor <;> lia
      ·clear * - hn mh dl hy sharp fee yh eb ez h3 h4 h5; constructor <;> lia
     ·by_cases h5:τ/4≤ 1
      ·clear * - ha dv hn mh pl hy eb h0 h2 h4 h5; constructor <;> lia
      ·clear * - ha hn mh dl sharp fee yh eb h0 h4 h5; constructor <;> lia
    ·by_cases h4:τ/4≤ 1
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:a/2≤ 1
       ·by_cases h7:ρ≤ 0
        ·clear * - dl h2 h6 h7; constructor <;> lia
        ·by_cases h8:H≤ 1
         ·by_cases h9:a/2≤ 0
          ·clear * - hn mh fp yh eb h2 h3 h9; constructor <;> lia
          ·clear * - hn mh fp sharp eb h2 h3 h5 h7 h8 h9; constructor <;> lia
         ·by_cases h9:a/2≤ 0
          ·clear * - hn fp yh eb h2 h3 h8 h9; constructor <;> lia
          ·by_cases h10:t≤ 2
           ·clear * - hn tt fp eb h2 h3 h8 h9 h10; constructor <;> lia
           ·clear * - hn tt fp yh eb h3 h4 h7 h9 h10; constructor <;> lia
       ·clear * - dv dl hy no4 h2 h4 h5 h6; constructor <;> lia
      ·clear * - hn mh dl fp hy sharp yh eb h2 h5; constructor <;> lia
     ·clear * - hn mh dl fp sharp yl yh eb h2 h3 h4; constructor <;> lia
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4; constructor <;> lia
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; constructor <;> lia
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4; constructor <;> lia
     ·by_cases h5:a/2≤ 1
      ·clear * - ht hn mh fp hy ez h2 h4 h5; constructor <;> lia
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 1
       ·by_cases h7:a≤ 4
        ·clear * - ht dv hn mh fp pol ez h2 h4 h5 h7; constructor <;> lia
        ·clear * - ht dv pol yl h2 h6 h7; constructor <;> lia
       ·clear * - ht dv hn mh fp hy pol ez h2 h6; constructor <;> lia
   ·clear * - hn mh dl fp hy sharp yh eb ez h1 h2; constructor <;> lia
theorem c9a_2_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ+242886*i:=(_b10m1 s dv jl).1
set_option maxHeartbeats 4000000 in
private theorem _b10m2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 (441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*max 0 (τ-4)+539295*φ-4447079) ∧
 (441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*max 0 (τ-4)+552815*φ-4447079):=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0≤max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4≤max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4≤ 0
 ·clear * - dv mh dl pl tr yl ez h0; constructor <;> lia
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -3
  ·by_cases h2:τ/4≤ 1
   ·clear * - dv dl hy tr h0 h1 h2; constructor <;> lia
   ·clear * - mh dl tr fee yh eb h2; constructor <;> lia
  ·by_cases h2:ρ≤ 2
   ·by_cases h3:t≤ 1
    ·clear * - tt mh dl tr tx yh h0 h1 h2 h3; constructor <;> lia
    ·clear * - tt fp tr yh eb h0 h1 h3; constructor <;> lia
   ·clear * - mh fp tr yh eb h1 h2; constructor <;> lia
theorem c9a_3_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*max 0 (τ-4)+539295*φ-4447079:=(_b10m2 s dv jl).1
set_option maxHeartbeats 4000000 in
theorem c9a_4_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤441532*(8*a+20*ρ-8*τ)+770507*H-302763*a+246111*y-805099*τ+749072*(if τ=8 then τ else max 0 (τ-4))+539295*φ:=(outerPack78 s dv jl).2.1
theorem cert9a_u9 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik9 ⟨441532,770507,-302763,246111,-805099,749072,539295⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0_u9 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_1_u9 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_2_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_3_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_4_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

set_option maxHeartbeats 3800000
theorem c9a_0_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*max 0 (τ-4)+552815*φ+8990289:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee74:=uAB0 s j dv (by omega) (by omega) (by split_ifs at hy <;>omega) (by split_ifs at hy <;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - fee74 big ha ht mh hy pol pl; lia
set_option maxHeartbeats 3000000 in
theorem c9a_1_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ+4494195:=(pairedNode78 s dv jl early).2.2.2
theorem c9a_2_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ:=(_b10m1 s dv jl).2
theorem c9a_3_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*max 0 (τ-4)+552815*φ-4447079:=(_b10m2 s dv jl).2
theorem c9a_4_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439641*(8*a+20*ρ-8*τ)+784741*H-301869*a+244500*y-778532*τ+756144*(if τ=8 then τ else max 0 (τ-4))+552815*φ:=(outerPack78 s dv jl).2.2
theorem cert9a_uR {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik9 ⟨439641,784741,-301869,244500,-778532,756144,552815⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_1_uR row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_2_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_3_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_4_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R≤W-4):
 paid74 W n0 n1 v den E i m:=by
 apply paid74.pair
 · have data:=invoice _ _ (cert9a_u9 level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (cert9a_uR level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal9aStep63
end ProofsBetaCross9a69

section ProofsBetaLocal10bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem usw {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (j:1≤l∧l≤2)
 (dy:8*a+20*ρ-8*τ≥0) (h:0≤H) (lo:0≤y) (hi:y≤1)
 (pl:-1≤φ) (big:8≤τ) :
 2*τ-a-y-ρ-t-4≤4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0≤t:=by omega
 have law:=s.law64 (by omega) big
 have bp:0≤ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt big h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases (show l=1∨l=2 by omega) with ll|ll
  ·have fee:=law.one ll neg
   clear * - fee nt bp pl
   omega
  ·have fee:=law.two ll
   unfold fee64 root1 at fee
   clear * - fee nt bp pl
   omega
 clear * - pl neg nt
 omega
/- On the first level the fee is bounded by the parity of t. On the
   second level t itself is even. Use separate linear combinations to
   retain each of these gains before applying the common rate. -/
private theorem _b10m4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 (441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*max 0 (τ-4)+400848*φ+8990289) ∧
 (441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*max 0 (τ-4)+396624*φ+8990289):=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   have fee73:=f.s step
   clear * - tt ha dv pl par mh pol az ht hy fee73
   by_cases zz:τ=0
   · subst τ;lia
   by_cases sm:τ=4
   · subst τ;lia
   have hi:8≤τ:=by lia
   constructor <;> lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;constructor <;> lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl; constructor <;> lia
theorem uBWF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*max 0 (τ-4)+400848*φ+8990289:=(_b10m4 s dv jl step).1
theorem uBWG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ+4494195+242886*i:=by
 have charge77:τ=4→a=3→H=4→ρ=0→y=1→t=4→4≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.second step (by decide)
  norm_num [zz,ufA] at v
  exact v
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a
     have fp:=f.s step
     clear * - hn pay ha tt hpos hh dv pl par hy fp charge77
     lia
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;lia
   by_cases eight:τ=8
   · subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,rfl,rfl⟩:=_deE0 de3;lia
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl; lia
private theorem _b10m5 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 (441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ+242886*i) ∧
 (441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ+0*i):=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;lia
     subst a;have :=pos de3;have :=no4 de3 rfl;lia
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;lia
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,rfl,rfl⟩:=_deE0 de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; constructor <;> lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; constructor <;> lia
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,rfl,rfl⟩:=_deO0 de4
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   · subst τ;lia
   have hi:8≤τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn pay az y1;lia
   have fe:=fee71 hi
   clear * - hn pay hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   · have high:12≤τ:=by clear * - hn pay hi dv a0;lia
     constructor <;> lia
   constructor <;> omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have even70:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1≤H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 even70 dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12≤τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     constructor <;> lia
   clear * - ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   constructor <;> lia
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; lia
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> lia
theorem uBWH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ+242886*i:=(_b10m5 s dv jl step).1
private theorem _b10m6 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 (441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*max 0 (τ-4)+400848*φ-4447079) ∧
 (441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*max 0 (τ-4)+396624*φ-4447079):=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 · subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;lia
   constructor <;> lia
 by_cases he8:τ=8
 · subst τ;lia
 have h12:12≤τ:=by lia
 have even70:=f.az j.1
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·constructor <;> lia
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> lia
theorem uBWI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*max 0 (τ-4)+400848*φ-4447079:=(_b10m6 s dv jl step).1
private theorem exteriorHigh78 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (hi:8≤τ) :
 (l=1→(441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ) ∧
 (441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ)) ∧
 (l=2→(441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*(if τ=8 then τ else max 0 (τ-4))+504248*φ) ∧
 (441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*(if τ=8 then τ else max 0 (τ-4))+541248*φ)):=by
 have ha:=s.ha
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,_,_,_,_,_,_⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by omega)
 have az:=fl.az jl.1
 have pl:=(fl.pair68 jl.2).1
 have fee:=usw s jl d mh yl yh pl hi
 have y0:=yu (by omega)
 subst y
 have alt:3*a≤8*a+20*ρ-8*τ+3*H ∨ a+16*τ≤8*a+20*ρ-8*τ:=by clear * - ext mh d;omega
 rw[max_eq_right (by omega:0≤τ-4)]
 by_cases ei:τ=8
 ·rw[if_pos ei]
  clear * - alt d mh ha tt fee pl ei
  rcases alt with h|h <;> constructor <;> intro step <;> lia
 rw[if_neg ei]
 have next:12≤τ:=by clear * - hi dv ei;omega
 by_cases big:8≤8*a+20*ρ-8*τ
 ·clear * - alt big mh ha tt fee pl next
  rcases alt with h|h <;> constructor <;> intro step <;> lia
 have ah:a≤H+1:=by clear * - ext ha mh big next;omega
 by_cases four:8*a+20*ρ-8*τ=4
 ·have p:16≤τ ∨ 5≤a:=by clear * - next dv ha az four;omega
  rw[four]
  clear * - four p next ah tt ha mh fee
  rcases p with h|h <;> constructor <;> intro step <;> lia
 have zero:8*a+20*ρ-8*τ=0:=by clear * - d big four;omega
 have ah:a≤H:=by clear * - ext ha mh next zero;omega
 have ev:a%2=0:=by clear * - zero az;omega
 rw[zero,ev]
 have tie1 (hl:l=1) (e:τ=12) (p:a=2) (v:t=2):18≤φ:=by
  have c:=(s.law64 (by omega) hi).one hl (by clear * - zero e p;omega)
  unfold ufA at c
  clear * - c p v zero e
  omega
 have tie2 (hl:l=2) (e:τ=12) (p:a=2) (v:t=2):4≤φ:=by
  have c:=(s.law64 (by omega) hi).two hl
  unfold fee64 ufA root1 at c
  clear * - c p v zero e
  omega
 clear * - tie1 tie2 zero tt fee next ev ah ha dv
 have pay:16*τ-11*a-5*H-40≤40*φ:=by clear * - zero tt fee;omega
 by_cases big:20≤τ
 ·clear * - pay ah big ha
  constructor <;> intro step <;> lia
 have p:6≤a ∨ (τ=12 ∧ a=2):=by clear * - big next zero ha dv ev;omega
 rcases p with p|⟨e,p⟩
 ·clear * - pay ah next p
  constructor <;> intro step <;> lia
 by_cases v:t=2
 ·constructor
  ·intro h;have:=tie1 h e p v;lia
  ·intro h;have:=tie2 h e p v;lia
 constructor <;> intro step <;> lia
private theorem exteriorLow78 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (lo:τ<8) :
 (l=1→(EarlyInfo68 l a ρ τ y t φ→(441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ)) ∧
 (441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ)) ∧
 (l=2→EarlyInfo68 l a ρ τ y t φ→(441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*(if τ=8 then τ else max 0 (τ-4))+504248*φ) ∧
 (441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*(if τ=8 then τ else max 0 (τ-4))+541248*φ)):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,_,pol,_,_,_,tr2⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by omega)
 have az:=fl.az jl.1
 obtain ⟨pl,par⟩:=fl.pair68 jl.2
 have ht0:τ=0 ∨ τ=4:=by clear * - ht dv lo;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases ht0 with rfl|rfl
 · by_cases z:8*a+20*ρ-8*0=0
   ·have ea:=(s.extra rfl).2.2.1 z rfl
    have ey:y=0:=by clear * - ea z az yl yh;omega
    have good:H=0→0≤φ:=by
     intro h
     exact par az (by clear * - h ey ea z tt;omega)
    rw[z,ea,ey]
    clear * - mh pl good
    constructor <;> intro step <;> lia
   by_cases four:8*a+20*ρ-8*0=4
   ·have alt:a≤3∨8≤a:=by clear * - four;omega
    rw[four] at pol ⊢
    have bd:a≤2+H+y:=by clear * - alt tt pol mh yl yh;omega
    clear * - bd mh yl yh pl
    constructor <;> intro step <;> lia
   have big:8≤8*a+20*ρ-8*0:=by clear * - z four d;omega
   have bd:a≤8*a+20*ρ-8*0+3*y+H:=by clear * - pol big yl mh;omega
   clear * - bd big mh yl yh pl
   constructor <;> intro step <;> lia
 have y0:=yu (by decide)
 subst y
 by_cases sm:8*a+20*ρ-8*4<12
 · have bound:4*a≤8*a+20*ρ-8*4+4*H:=by clear * - ext ha mh sm;omega
   by_cases eight:8*a+20*ρ-8*4=8
   ·have alt:a=0∨10≤a:=by clear * - ha az eight;omega
    rw[eight] at bound ⊢
    rcases alt with eq|large
    ·rw[eq]
     constructor
     ·intro step;clear * - mh pl;lia
     intro step early
     have both:H≠0:=by
      intro h
      have r:ρ=2:=by clear * - eq eight;omega
      have v:t=0:=by clear * - eq h tt;omega
      subst a H ρ t
      have e:=early.law (by unfold uiu ufA;omega)
      have bad:=(e.shifted (by omega)).1 (by decide)
      norm_num [zz,root1] at bad
     clear * - mh both pl
     lia
    clear * - bound large pl
    constructor <;> intro step <;> lia
   by_cases four:8*a+20*ρ-8*4=4
   ·have alt:7≤a:=by clear * - ha az four;omega
    rw[four] at bound ⊢
    have high:a≤H:=by clear * - tt bound;omega
    clear * - high alt pl
    constructor <;> intro step <;> lia
   have zero:8*a+20*ρ-8*4=0:=by clear * - sm eight four d;omega
   have alt:a=4∨14≤a:=by clear * - ha az zero;omega
   rw[zero] at bound ⊢
   rcases alt with eq|large
   ·have r:ρ=0:=by clear * - eq zero;omega
    have lim:=tr2 rfl eq r
    rw[eq]
    by_cases h:H=4
    ·obtain ⟨gain,ne⟩:=s.boost rfl rfl eq r h jl.2
     constructor
     ·intro step
      constructor
      ·intro early
       have v:t=4:=by clear * - eq h tt;omega
       subst a H ρ t
       have e:=early.law (by unfold uiu ufA;omega)
       have cp:=e.second step (by decide)
       norm_num [fee64,ufA,zz,root1] at cp <;> lia
      clear * - h gain
      lia
     intro step
     exact False.elim (ne step)
    have big:8≤H:=by clear * - eq lim tt bound h;omega
    clear * - big pl
    constructor <;> intro step <;> lia
   clear * - large bound pl
   constructor <;> intro step <;> lia
 clear * - sm ha mh ext pl tt
 constructor <;> intro step <;> lia
theorem uBWJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤449126*(8*a+20*ρ-8*τ)+631555*H-224563*a+328988*y-744352*τ+779779*(if τ=8 then τ else max 0 (τ-4))+400848*φ:=by
 by_cases hi:8≤τ
 ·exact ((exteriorHigh78 s dv jl hi).1 step).1
 exact ((exteriorLow78 s dv jl (lt_of_not_ge hi)).1 step).1 early
theorem uBYP {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=1):
 uik9 ⟨449126,631555,-224563,328988,-744352,779779,400848⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWF row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWG row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWH row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWI row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWJ row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uBWK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*max 0 (τ-4)+396624*φ+8990289:=(_b10m4 s dv jl step).2
theorem uBWL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ+4494195+0*i:=by
 have e76:τ=4→a=3→H= 4→ρ=0→y=1→t=4→4≤φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.second step (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a;clear * - hn pay ha tt hh pl par hy e76;by_cases z76:z=0 <;> lia
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small;lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;lia
   by_cases eight:τ=8
   · subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,rfl,rfl⟩:=_deE0 de3;lia
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl; lia
theorem uBWM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ+0*i:=(_b10m5 s dv jl step).2
theorem uBWN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*max 0 (τ-4)+396624*φ-4447079:=(_b10m6 s dv jl step).2
theorem uBWO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤443182*(8*a+20*ρ-8*τ)+676135*H-221591*a+321413*y-750210*τ+789193*(if τ=8 then τ else max 0 (τ-4))+396624*φ:=by
 by_cases hi:8≤τ
 ·exact ((exteriorHigh78 s dv jl hi).1 step).2
 exact ((exteriorLow78 s dv jl (lt_of_not_ge hi)).1 step).2
theorem uBYQ {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=1):
 uik9 ⟨443182,676135,-221591,321413,-750210,789193,396624⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWK row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWL row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWM row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWN row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWO row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uBWP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*max 0 (τ-4)+504248*φ+8990289:=by
 have e76:τ=4→a=0→H= -1→ρ=1→y=1→t=0→False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   clear * - e76 tt ha dv pl par mh pol az ht hy
   by_cases zz:τ=0
   · subst τ;lia
   by_cases sm:τ=4
   · subst τ;lia
   have hi:8≤τ:=by lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl; lia
theorem uBWQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*(if τ=8 then τ else max 0 (τ-4))+504248*φ+4494195+242886*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee78:8≤τ→fee64 (root1 (a+y+ρ-2*τ) t) t (ufA a ρ τ y t)≤φ:=fun h=>(s.law64 (by omega) h).two step
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; lia
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - fee78 hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;lia
   by_cases eight:τ=8
   · subst τ;lia
   by_cases z78:τ=0
   · subst τ;lia
   have fe:=fee78 (by omega)
   unfold fee64 root1 ufA at fe
   lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,rfl,rfl⟩:=_deE0 de3;lia
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl; lia
theorem uBWR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*(if τ=8 then τ else max 0 (τ-4))+504248*φ+242886*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;lia
     subst a;have :=pos de3;have :=no4 de3 rfl;lia
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;lia
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,rfl,rfl⟩:=_deE0 de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; lia
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,rfl,rfl⟩:=_deO0 de4
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have evenT73:=f.sz (by omega)
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   · subst τ;lia
   have hi:8≤τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn pay az y1;lia
   have fe:=fee71 hi
   clear * - hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12≤τ:=by clear * - hn pay hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have even70:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1≤H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - s step bound ha y1 even70 dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12≤τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     have fe:=(s.law64 (by omega) (by omega)).two step
     unfold fee64 root1 ufA at fe
     lia
   clear * - ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; lia
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> lia
private theorem _b10m7 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 (441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*max 0 (τ-4)+504248*φ-4447079) ∧
 (441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*max 0 (τ-4)+541248*φ-4447079):=by
 have parity77:τ=4→a=1→H=2→ρ=2→y=1→t=2→False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [zz,root1] at v
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 · subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;lia
   constructor <;> lia
 by_cases he8:τ=8
 · subst τ;lia
 have h12:12≤τ:=by lia
 have even70:=f.az j.1
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·constructor <;> lia
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> lia
theorem uBWS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*max 0 (τ-4)+504248*φ-4447079:=(_b10m7 s dv jl step early).1
theorem uBWT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤435058*(8*a+20*ρ-8*τ)+737065*H-217529*a+316336*y-856896*τ+903336*(if τ=8 then τ else max 0 (τ-4))+504248*φ:=by
 by_cases hi:8≤τ
 ·exact ((exteriorHigh78 s dv jl hi).2 step).1
 exact ((exteriorLow78 s dv jl (lt_of_not_ge hi)).2 step early).1
theorem uBYR {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=2):
 uik9 ⟨435058,737065,-217529,316336,-856896,903336,504248⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWP row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWQ row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWR row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWS row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWT row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

private theorem feeU77 {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (step:l=2)
 (dy:-12≤8*a+20*ρ-8*τ) (h:-1≤H) (node:y=if 0<τ then 1 else 0)
 (pl:-1≤φ) (big:8≤τ) :
 2*τ-a-y-ρ-t-4≤4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have hy:y=1:=node.trans (if_pos (by omega))
 have nt:0≤t:=by omega
 have bp:0≤ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt big h hy
  omega
 have fee:=(s.law64 (by omega) big).two step
 unfold fee64 root1 at fee
 clear * - fee nt bp pl
 omega
theorem uBWU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*max 0 (τ-4)+541248*φ+8990289:=by
 have e76:τ=4→a=0→H= -1→ρ=1→y=1→t=0→False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have gain77:=feeU77 s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
 by_cases large:8≤τ
 · have one:y=1:=hy.trans (if_pos (by omega))
   have paid77:=gain77 (by omega)
   have sharp77:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at sharp77
   have odd77:a%2≤1:=by omega
   have charge77:τ-4≤max 0 (τ-4):=le_max_right _ _
   rcases sharp77 with q|q|q <;>
    linarith only [mh,ha,large,q,paid77,tt,odd77,charge77,one,d]
 have short:τ=0∨τ=4:=by clear * - large dv ht;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   clear * - e76 tt ha dv pl par mh pol az ht hy short
   by_cases zz:τ=0
   · subst τ;lia
   by_cases sm:τ=4
   · subst τ;lia
   clear * - dv ht zz sm short
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1;rcases short with rfl|rfl <;> lia
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl; lia
theorem uBWV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*(if τ=8 then τ else max 0 (τ-4))+541248*φ+4494195+0*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have gain77:=feeU77 s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; lia
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,rfl,rfl⟩:=_deE (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; lia
 have dlo: -4≤8*a+20*ρ-8*τ:=by clear * - d de1;omega
 by_cases large:12≤τ
 · have one:y=1:=hy.trans (if_pos (by omega))
   have paid77:=gain77 (by omega)
   have sharp77:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at sharp77
   have odd77:a%2≤1:=by omega
   have charge77:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by split <;> omega
   rcases sharp77 with q|q|q <;>
    linarith only [mh,ha,large,q,paid77,tt,odd77,charge77,one,dlo]
 have short:τ=0∨τ=4∨τ=8:=by clear * - large dv ht;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,rfl,rfl⟩:=_deO (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par short
   by_cases small:τ=4
   · subst τ;lia
   by_cases eight:τ=8
   · subst τ;lia
   have zero:τ=0:=by clear * - small eight short;omega
   subst τ;lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,rfl,rfl⟩:=_deE0 de3;rcases short with rfl|rfl|rfl <;> lia
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl; lia
theorem uBWW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*(if τ=8 then τ else max 0 (τ-4))+541248*φ+0*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have gain77:=feeU77 s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;lia
     subst a;have :=pos de3;have :=no4 de3 rfl;lia
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;lia
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,rfl,rfl⟩:=_deE0 de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; lia
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,rfl,rfl⟩:=_deO0 de4
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have evenT73:=f.sz (by omega)
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   · subst τ;lia
   have hi:8≤τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn pay az y1;lia
   have fe:=fee71 hi
   clear * - hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12≤τ:=by clear * - hn pay hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have even70:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1≤H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 even70 dv mh pl tt hn pos70 gain77 ts77
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12≤τ:=by clear * - h4 h8 pos70 dv;omega
     rw[if_neg h8,max_eq_right (by omega)]
     have paid77:=gain77 (by omega)
     have odd77:(τ-5*z+1)%2≤1:=by omega
     linarith only [paid77,tt,y1,bound,hi,mh,odd77]
   clear * - ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; lia
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> lia
theorem uBWX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*max 0 (τ-4)+541248*φ-4447079:=(_b10m7 s dv jl step early).2
theorem uBWY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)≤422845*(8*a+20*ρ-8*τ)+828659*H-211419*a+300852*y-912906*τ+944425*(if τ=8 then τ else max 0 (τ-4))+541248*φ:=by
 by_cases hi:8≤τ
 ·exact ((exteriorHigh78 s dv jl hi).2 step).2
 exact ((exteriorLow78 s dv jl (lt_of_not_ge hi)).2 step early).2
theorem uBYS {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=2):
 uik9 ⟨422845,828659,-211419,300852,-912906,944425,541248⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWU row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWV row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWW row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWX row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWY row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uCgM {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid un9 4337360 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (uBYP level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (uBYR level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem uCgN {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid upR 4295666 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (uBYQ level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (uBYS level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem pay10b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 paid74 W n0 n1 v den E i m:=by
 exact paid74.pair (uCgM b invoice level jl infty) (uCgN b invoice level jl infty)
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal10bStep63
