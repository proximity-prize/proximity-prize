import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option linter.all false

section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem feeZero72 {a ρ τ y t φ:ℤ}
 (big:8≤τ) (ha:0≤a) (ht:0≤t) (d:-12≤8*a+20*ρ-8*τ) (hy:y=1)
 (ff:fee64 (a+y+ρ-2*τ) t (levelBudget64 a ρ τ y t)≤φ):
 -(a+y+ρ-2*τ)-1≤φ ∨ 2*φ≥t-(a+y+ρ-2*τ)-2:=by
 have z:=show 0≤levelBudget64 a ρ τ y t by unfold levelBudget64;omega
 unfold fee64 at ff
 omega
theorem c9a_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*max 0 (τ-4)+410*φ+9137:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9a_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*(if τ=8 then τ else max 0 (τ-4))+410*φ+4567+93*i:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases local70:8*a+20*ρ-8*τ= -8 ∧ τ=4
 · obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=pay
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
   subst a;clear * - hn hp ha tt hh pl par hy;omega
 suffices aux:433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*(if τ=8 then τ else max 0 (τ-4))+410*φ+4567 by omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   ·exact (local70 ⟨de1,small⟩).elim
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
   · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
     · have bA':=bA hneg htz
       clear * - ha hi tt hh dv fa bA';omega
     · clear * - ha hi tt hh dv fa hneg htz;omega
   clear * - ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   have fee72 (bg:8≤τ):=feeZero72 bg ha (by clear * - tt ha mh hy;omega) (by clear * - de2;omega)
    (by clear * - bg hy;omega) ((s.law64 (by omega) bg).zero j)
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par fee72
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12≤τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   have row72:=fee72 (by omega)
   clear * - hi70 ha tt mh dv pl hy pol az par row72
   by_cases far70:36≤τ
   ·omega
   rcases (show τ=12∨τ=16∨τ=20∨τ=24∨τ=28∨τ=32 by clear * - hi70 far70 dv;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   clear * - ha ht tt mh hy pol fa dv pl par
   by_cases zero70:τ=0
   ·subst τ;grind -ring
   by_cases few70:τ=4
   ·subst τ;grind -ring
   by_cases eq70:τ=8
   ·subst τ;grind -ring
   have lo70:12≤τ:=by omega
   rw[if_neg eq70,max_eq_right (by omega)]
   by_cases far70:16≤τ
   ·omega
   have u70:τ=12:=by clear * - lo70 far70 dv;omega
   subst τ;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;omega
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · rw[eq2];clear * - eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0 <;> omega
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl;omega
theorem c9a_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*(if τ=8 then τ else max 0 (τ-4))+410*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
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
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   clear * - ha hi tt hpos dv fa bA;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - small ha ht mh dv hτ0 tt hy;omega
   have az:=f.a j
   have fee72 (bg:8≤τ):=feeZero72 bg ha (by clear * - tt ha mh hy;omega) (by clear * - de4;omega)
    (by clear * - bg hy;omega) ((s.law64 (by omega) bg).zero j)
   clear * - bound ht ha dv hτ0 hy pl az par tt fee72
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   have row72:=fee72 hi
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9a_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*max 0 (τ-4)+410*φ-4504:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases bg:8≤τ
 ·have fee72:=feeZero72 bg ha (by clear * - tt ha mh hy;omega) (by clear * - d;omega)
   (by clear * - bg hy;omega) ((s.law64 (by omega) bg).zero j)
  grind -ring
 grind -ring
theorem c9a_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 433*(a%2)≤434*(8*a+20*ρ-8*τ)+814*H-286*a+225*y-835*τ+902*(if τ=8 then τ else max 0 (τ-4))+410*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have noFour:=s.exteriorFour66
 have law (hτ:8≤τ) : min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)≤φ:=
  (s.law64 (by omega) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases hτ:8≤τ
 · have v:=law hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   have lo:a≤8*a+20*ρ-8*τ+H:=by clear * - d pol mh;omega
   have easy (neg:a+0+ρ-2*τ≤0) : -(a+0+ρ-2*τ)-2 ≤ 2*φ:=by
    clear * - v neg ha d tt mh hτ
    omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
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
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;omega
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;omega
   subst a;grind -ring
 have h20:20≤8*a+20*ρ-8*τ:=by clear * - big eq;omega
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv;omega
theorem cert9a {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check65 ⟨434000,814000,-286000,225000,-835000,902000,410000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R≤W-4):
 Rate.paid marked70 4306300 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9a level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal9aStep63
