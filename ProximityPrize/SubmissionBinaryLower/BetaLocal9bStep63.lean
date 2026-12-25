import ProximityPrize.SubmissionBinaryLower.BetaOrders66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9b_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 433*(a%2)≤446*(8*a+20*ρ-8*τ)+691*H-259*a+262*y-703*τ+781*max 0 (τ-4)+544*φ+9137:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   by_cases hτ:τ=0
   · subst τ; omega
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.polar63 (by decide) (by omega)
   norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at pol0
   have ap:a%2=0:=by have:=f.az j.1;omega
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9b_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 433*(a%2)≤446*(8*a+20*ρ-8*τ)+691*H-259*a+262*y-703*τ+781*(if τ=8 then τ else max 0 (τ-4))+544*φ+4568:=by
 have j:=jl;have jl:l≤2:=by omega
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
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9b_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 433*(a%2)≤446*(8*a+20*ρ-8*τ)+691*H-259*a+262*y-703*τ+781*(if τ=8 then τ else max 0 (τ-4))+544*φ:=by
 have j:=jl;have jl:l≤2:=by omega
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
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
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
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - small ha ht mh dv hτ0 tt hy;omega
   have az:=f.az j.1
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   · rw[if_pos h8];omega
   have h12:12≤τ:=by omega
   by_cases eq:τ-5*z-2=0 <;> omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a≤8:=(pol.resolve_right (by omega)).2.trans de5.le
     subst τ;omega
   have node:=s.double63 (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4≤τ:=by omega
   have ah:a≤H+1:=by omega
   by_cases h4:τ=4
   · have hH:1≤H:=by
       by_contra! he
       have a1:a=1:=by omega
       clear * - de5 h4 a1
       omega
     omega
   have hi:8≤τ:=by omega
   split_ifs <;> omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   by_cases hτ:τ=0
   · subst τ;omega
   have boundNode:=s.double63 (by omega)
   have yp:y=1:=hy.trans (if_pos (by omega))
   have lower:4≤τ:=by omega
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9b_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 433*(a%2)≤446*(8*a+20*ρ-8*τ)+691*H-259*a+262*y-703*τ+781*max 0 (τ-4)+544*φ-4504:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 subst a
 by_cases h0:τ=0
 · subst τ;omega
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;omega
   omega
 by_cases he8:τ=8
 · subst τ;omega
 have h12:12≤τ:=by omega
 by_cases big:24≤τ
 · omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> omega
theorem c9b_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 433*(a%2)≤446*(8*a+20*ρ-8*τ)+691*H-259*a+262*y-703*τ+781*(if τ=8 then τ else max 0 (τ-4))+544*φ:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hi:12≤τ
   · have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.law64 (by omega) (by omega)
     have big:12≤τ:=hi
     by_cases e:8≤H
     · clear * - big ah e pl eq ha
       omega
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
     have hh:0≤ρ:=by omega
     have neg:a+y+ρ-2*τ<0:=by omega
     have ht0:0≤t:=by omega
     have cut:a=0→13≤τ:=by intro h0;omega
     have bp:0≤levelBudget64 a ρ τ y t:=by
       unfold levelBudget64
       clear * - ha tt hh eq mh big
       omega
     have bound:2*τ-a-ρ-t-4≤4*φ:=by
       rcases (show l=1∨l=2 by omega) with ll|ll
       · have fee:=law.one ll neg
         clear * - big ah e eq ha de3 tt bp fee ht0
         omega
       · have fee:=law.two ll
         unfold fee64 root1 at fee
         clear * - big ah e eq ha de3 tt bp fee ht0
         omega
     rw[even]
     clear * - big ah cut eq ha de3 tt bound
     by_cases zero:a=0 <;> omega
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   rw [de6] at pol
   clear * - ea mh yl yh pl dv yu ht ha pol az tt par
   by_cases z:τ=0
   ·subst τ;omega
   have y0:=yu (by omega);subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8≤τ:=by omega
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;omega
 have h8:8≤τ:=by omega
 omega
theorem cert9b {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2):
 Check65 ⟨446000,691000,-259000,262000,-703000,781000,544000⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c9b_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9b_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9b_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9b_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9b_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:A+4*R≤W-4):
 Rate.paid cross 4270241 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9b level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
