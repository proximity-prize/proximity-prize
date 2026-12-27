import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option linter.all false
set_option Elab.async false
section ProofsBetaLocal10Step63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c10_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*max 0 (τ-4)+417*φ+9056:=by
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
theorem c10_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ+4527+116*i:=by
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
 suffices aux:445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ+4527 by omega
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
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12≤τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - hi70 ha tt mh dv pl hy pol az par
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
theorem c10_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ:=by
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
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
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
theorem c10_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*max 0 (τ-4)+417*φ-4506:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c10_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ:=by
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
theorem cert10 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check65 ⟨432000,749000,-205000,303000,-852000,934000,417000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid marked70 4300310 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaLocal10Step63

section ProofsBetaCross9a69
set_option linter.all false
set_option Elab.async false
section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9a_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*max 0 (τ-4)+408*φ+9056:=by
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
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ+4527+116*i:=by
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
 suffices aux:445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ+4527 by omega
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
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12≤τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - hi70 ha tt mh dv pl hy pol az par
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
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ:=by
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
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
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
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*max 0 (τ-4)+408*φ-4506:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c9a_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ:=by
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
 Check65 ⟨437000,797000,-293000,228000,-807000,876000,408000⟩ marked70 h l:=by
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
 Rate.paid marked70 4300310 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9a level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal9aStep63
end ProofsBetaCross9a69

section ProofsBetaLocal10bStep63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem long_fee68 {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (j:1≤l∧l≤2)
 (dy:8*a+20*ρ-8*τ≥0) (h:0≤H) (lo:0≤y) (hi:y≤1)
 (pl:-1≤φ) (big:8≤τ) :
 2*τ-a-y-ρ-t-4≤4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0≤t:=by omega
 have law:=s.law64 (by omega) big
 have bp:0≤levelBudget64 a ρ τ y t:=by
  unfold levelBudget64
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
theorem c10b1_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 445*(a%2)≤442*(8*a+20*ρ-8*τ)+685*H-221*a+321*y-765*τ+851*max 0 (τ-4)+402*φ+9056:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   have az:=f.az j.1
   subst a
   have fee73:=f.s step
   clear * - tt ha dv pl par mh pol az ht hy fee73
   by_cases zz:τ=0
   · subst τ;omega
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10b1_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 445*(a%2)≤442*(8*a+20*ρ-8*τ)+685*H-221*a+321*y-765*τ+851*(if τ=8 then τ else max 0 (τ-4))+402*φ+4527+116*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;omega
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases floor_cases68 j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;omega
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;omega
 clear * - hn pay big ha ht mh hy pol pl;omega
theorem c10b1_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 445*(a%2)≤442*(8*a+20*ρ-8*τ)+685*H-221*a+321*y-765*τ+851*(if τ=8 then τ else max 0 (τ-4))+402*φ+116*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;omega
   subst a
   rcases floor_cases68 j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    long_fee68 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn pay az y1;omega
   have fe:=fee71 hi
   clear * - hn pay hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   · have high:12≤τ:=by clear * - hn pay hi dv a0;omega
     omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.double63
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have even70:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1≤H+1:=by clear * - bd ha mh dv pos70;omega
     clear * - bound ha y1 even70 dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;omega
     have hi:12≤τ:=by omega
     rw[if_neg h8,max_eq_right (by omega)]
     omega
   clear * - ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by omega
   subst τ;omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=doubleTwelve70 s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c10b1_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 445*(a%2)≤442*(8*a+20*ρ-8*τ)+685*H-221*a+321*y-765*τ+851*max 0 (τ-4)+402*φ-4506:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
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
 have even70:=f.az j.1
 have fe:=long_fee68 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> omega
theorem c10b1_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 445*(a%2)≤442*(8*a+20*ρ-8*τ)+685*H-221*a+321*y-765*τ+851*(if τ=8 then τ else max 0 (τ-4))+402*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=long_fee68 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases floor_cases68 j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold levelBudget64 at c
      omega
     ·have c:=law.two h2
      unfold fee64 levelBudget64 root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> omega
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
   by_cases huge:8≤τ
   ·have fe:=long_fee68 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    omega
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
theorem cert10b1 {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=1):
 Check65 ⟨442000,685000,-221000,321000,-765000,851000,402000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c10b1_0 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b1_1 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b1_2 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b1_3 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b1_4 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem c10b2_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 4450*(a%2)≤4441*(8*a+20*ρ-8*τ)+6692*H-2220*a+3344*y-7476*τ+8126*max 0 (τ-4)+4012*φ+90560:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   have az:=f.az j.1
   subst a
   clear * - tt ha dv pl par mh pol az ht hy
   by_cases zz:τ=0
   · subst τ;omega
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10b2_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 4450*(a%2)≤4441*(8*a+20*ρ-8*τ)+6692*H-2220*a+3344*y-7476*τ+8126*(if τ=8 then τ else max 0 (τ-4))+4012*φ+45270+1160*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;omega
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases floor_cases68 j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;omega
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;omega
 clear * - hn pay big ha ht mh hy pol pl;omega
theorem c10b2_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 4450*(a%2)≤4441*(8*a+20*ρ-8*τ)+6692*H-2220*a+3344*y-7476*τ+8126*(if τ=8 then τ else max 0 (τ-4))+4012*φ+1160*i:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;omega
   subst a
   rcases floor_cases68 j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    long_fee68 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have evenT73:=f.sz (by omega)
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn pay az y1;omega
   have fe:=fee71 hi
   clear * - hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12≤τ:=by clear * - hn pay hi dv a0;omega
     omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.double63
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have even70:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1≤H+1:=by clear * - bd ha mh dv pos70;omega
     clear * - bound ha y1 even70 dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;omega
     have hi:12≤τ:=by omega
     rw[if_neg h8,max_eq_right (by omega)]
     omega
   clear * - ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by omega
   subst τ;omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=doubleTwelve70 s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c10b2_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 4450*(a%2)≤4441*(8*a+20*ρ-8*τ)+6692*H-2220*a+3344*y-7476*τ+8126*max 0 (τ-4)+4012*φ-45060:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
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
 have even70:=f.az j.1
 have fe:=long_fee68 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> omega
theorem c10b2_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 4450*(a%2)≤4441*(8*a+20*ρ-8*τ)+6692*H-2220*a+3344*y-7476*τ+8126*(if τ=8 then τ else max 0 (τ-4))+4012*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=long_fee68 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases floor_cases68 j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold levelBudget64 at c
      omega
     ·have c:=law.two h2
      unfold fee64 levelBudget64 root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> omega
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
   by_cases huge:8≤τ
   ·have fe:=long_fee68 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    omega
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
theorem cert10b2 {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=2):
 Check65 ⟨444100,669200,-222000,334400,-747600,812600,401200⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c10b2_0 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤100);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b2_1 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤100);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b2_2 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤100);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b2_3 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤100);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10b2_4 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤100);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay10b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid marked70 4300310 W n0 n1 v den E i m:=by
 rcases floor_cases68 jl with step|step
 · have data:=invoice _ _ (cert10b1 level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (cert10b2 level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaLocal10bStep63
