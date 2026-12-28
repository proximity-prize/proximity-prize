import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal10Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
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
  first | lia | omega
 have z:=(s.law64 (by omega) big).zero lev
 unfold fee64 at z
 clear * - pl nt bp z
 omega
theorem c10_0_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*max 0 (τ-4)+414620*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem c10_1_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*(if τ=8 then τ else max 0 (τ-4))+414620*φ+4494195+242886*i:=by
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
   subst a;clear * - hn hp ha tt hh pl par hy; first | lia | omega
 suffices aux:441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*(if τ=8 then τ else max 0 (τ-4))+414620*φ+4494195 by omega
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
     · clear * - ha hi tt hh dv fa hneg htz; first | lia | omega
   clear * - ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> first | lia | omega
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
 · rw[eq2];clear * - eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0 <;> first | lia | omega
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c10_2_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*(if τ=8 then τ else max 0 (τ-4))+414620*φ+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;omega
      ·clear * - hn mh dl hy sharp fee eb h3 h4 h5; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·by_cases h6:t≤ 0
       ·clear * - ha tt mh hy h2 h6;omega
       ·clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; first | lia | omega
      ·clear * - ha ht dv hn tt mh dl hy sharp fee pl yl yh eb ez e8 h0 h3 h4 h5; first | lia | omega
    ·by_cases h4:a/2≤ 1
     ·by_cases h5:H≤ 2
      ·by_cases h6:a/2≤ 0
       ·clear * - hn mh pl yh eb h2 h3 h6; first | lia | omega
       ·by_cases h7:a≤ 2
        ·by_cases h8:t≤ 2
         ·clear * - hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8; first | lia | omega
         ·clear * - tt yh h5 h7 h8;omega
        ·clear * - hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7; first | lia | omega
      ·by_cases h6:ρ≤ 0
       ·clear * - dl h2 h4 h6;omega
       ·clear * - hn fp yh eb h2 h3 h5 h6; first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:τ/4≤ 1
       ·clear * - dv dl hy no4 h2 h4 h5 h6; first | lia | omega
       ·clear * - ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6; first | lia | omega
      ·clear * - hn mh dl pl fp sharp yh eb h1 h2 h4 h5; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;omega
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;omega
     ·clear * - ht dv hn mh fp hy pol ez h2 h4; first | lia | omega
   ·clear * - ha hn mh dl fp sharp yh eb h1 h2; first | lia | omega
theorem c10_3_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*max 0 (τ-4)+414620*φ-4447079:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c10_4_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤433613*(8*a+20*ρ-8*τ)+734476*H-203380*a+309723*y-840545*τ+915830*(if τ=8 then τ else max 0 (τ-4))+414620*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have noFour:=s.uAeF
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
    first | lia | omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> first | lia | omega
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
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv; first | lia | omega
theorem cert10_u9 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik ⟨433613,734476,-203380,309723,-840545,915830,414620⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_1_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_2_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_3_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_4_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem c10_0_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*max 0 (τ-4)+418000*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem c10_1_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*(if τ=8 then τ else max 0 (τ-4))+418000*φ+4494195:=by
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
   subst a;clear * - hn hp ha tt hh pl par hy; first | lia | omega
 suffices aux:441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*(if τ=8 then τ else max 0 (τ-4))+418000*φ+4494195 by omega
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
     · clear * - ha hi tt hh dv fa hneg htz; first | lia | omega
   clear * - ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> first | lia | omega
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
 · rw[eq2];clear * - eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0 <;> first | lia | omega
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c10_2_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*(if τ=8 then τ else max 0 (τ-4))+418000*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;omega
      ·clear * - hn mh dl hy sharp fee eb h3 h4 h5; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·by_cases h6:t≤ 0
       ·clear * - ha tt mh hy h2 h6;omega
       ·clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; first | lia | omega
      ·clear * - ha hn mh dl hy sharp fee yl eb h0 h3 h4 h5; first | lia | omega
    ·by_cases h4:a/2≤ 1
     ·by_cases h5:H≤ 2
      ·by_cases h6:a/2≤ 0
       ·clear * - hn mh pl yh eb h2 h3 h6; first | lia | omega
       ·by_cases h7:a≤ 2
        ·by_cases h8:t≤ 2
         ·clear * - hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8; first | lia | omega
         ·clear * - tt yh h5 h7 h8;omega
        ·clear * - hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7; first | lia | omega
      ·by_cases h6:ρ≤ 0
       ·clear * - dl h2 h4 h6;omega
       ·clear * - hn fp yh eb h2 h3 h5 h6; first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:τ/4≤ 1
       ·clear * - dv dl hy no4 h2 h4 h5 h6; first | lia | omega
       ·clear * - ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6; first | lia | omega
      ·clear * - hn mh dl pl fp sharp yh eb h1 h2 h4 h5; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;omega
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;omega
     ·clear * - ht dv hn mh fp hy pol ez h2 h4; first | lia | omega
   ·clear * - ha hn mh dl fp sharp yh eb h1 h2; first | lia | omega
theorem c10_3_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*max 0 (τ-4)+418000*φ-4447079:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c10_4_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤432768*(8*a+20*ρ-8*τ)+737856*H-200000*a+303700*y-806000*τ+919210*(if τ=8 then τ else max 0 (τ-4))+418000*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have noFour:=s.uAeF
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
    first | lia | omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> first | lia | omega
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
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv; first | lia | omega
theorem cert10_uR {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik ⟨432768,737856,-200000,303700,-806000,919210,418000⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_1_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_2_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_3_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c10_4_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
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
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439478*(8*a+20*ρ-8*τ)+785866*H-301690*a+243817*y-793626*τ+760781*max 0 (τ-4)+551029*φ+8990289:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee74:=uAB0 s j dv (by omega) (by omega) (by split_ifs at hy <;>omega) (by split_ifs at hy <;>omega) pl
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
 clear * - fee74 big ha ht mh hy pol pl; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_1_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439478*(8*a+20*ρ-8*τ)+785866*H-301690*a+243817*y-793626*τ+760781*(if τ=8 then τ else max 0 (τ-4))+551029*φ+4494195+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:(a+y+ρ-2*τ)/2≤ -1
 ·by_cases h1:τ/4≤ 0
  ·clear * - ha dv dl yl h0 h1;omega
  ·by_cases h2:(a+y+ρ-2*τ)/2≤ -3
   ·by_cases h3:a/2≤ -1
    ·clear * - ha h3;omega
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:a≤ 0
      ·clear * - dl h1 h4 h5;omega
      ·by_cases h6:τ/4≤ 1
       ·by_cases h7:t≤ 1
        ·by_cases h8:ρ≤ 0
         ·clear * - dv dl hy h1 h2 h6 h8;omega
         ·clear * - dv tt hy mi yl h2 h4 h5 h6 h7 h8; first | lia | omega
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ -4
         ·clear * - dv dl yl h5 h6 h8;omega
         ·by_cases h9:a/2≤ 0
          ·by_cases h10:ρ≤ 0
           ·clear * - dl h1 h9 h10;omega
           ·clear * - dv hn tt fp yh eb h5 h6 h7 h10; first | lia | omega
          ·clear * - dv dl hy h1 h2 h6 h9;omega
       ·clear * - hn mh dl hy pol fee yh eb h2 h4 h6; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·clear * - ha dv hn mh pl yl eb h3 h4 h5; first | lia | omega
      ·by_cases h6:τ/4≤ 2
       ·clear * - dv hn mh dl fee yh e8 h4 h5 h6; first | lia | omega
       ·clear * - ha hn mh dl pl hy pol fee yh eb h6; first | lia | omega
   ·by_cases h3:τ/4≤ 1
    ·by_cases h4:a/2≤ 0
     ·clear * - hn mh fp yh eb h1 h2 h4; first | lia | omega
     ·by_cases h5:a≤ 2
      ·clear * - hn mh pl yh eb h1 h2 h4 h5; first | lia | omega
      ·by_cases h6:H≤ 1
       ·by_cases h7:ρ≤ 0
        ·clear * - hn mh pl fp pol yl yh eb h1 h2 h6 h7; first | lia | omega
        ·clear * - dv hn mh pl yl eb h3 h5 h7; first | lia | omega
       ·by_cases h7:ρ≤ 0
        ·by_cases h8:a/2≤ 1
         ·clear * - dl fp po pay yh eb h1 h2 h5 h6 h7 h8; first | lia | omega
         ·by_cases h9:(a+y+ρ-2*τ)/2≤ -2
          ·by_cases h10:a≤ 4
           ·by_cases h11:ρ≤ -1
            ·clear * - dl h1 h10 h11;omega
            ·clear * - hn fp yh eb h2 h3 h6 h8 h11; first | lia | omega
           ·clear * - dv dl hy h1 h3 h9 h10;omega
          ·clear * - hn dl fp pol pay yl yh eb h1 h5 h6 h9; first | lia | omega
        ·clear * - dv hn pl yl eb h3 h5 h6 h7; first | lia | omega
    ·clear * - hn mh dl fp pol yl yh eb h2 h3; first | lia | omega
 ·by_cases h1:τ/4≤ 0
  ·by_cases h2:a/2≤ -1
   ·clear * - ha h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·by_cases h5:a/2≤ 0
      ·clear * - ht dl h4 h5;omega
      ·by_cases h6:a≤ 2
       ·by_cases h7:ρ≤ -2
        ·clear * - ht dl h6 h7;omega
        ·clear * - dv hn mh fp yh ez h0 h1 h5 h7; first | lia | omega
       ·clear * - dv dl yl h1 h3 h6;omega
     ·clear * - ha dv hn mh fp ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:a/2≤ 1
     ·clear * - ht hn mh fp hy ez h1 h3 h4; first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ 1
      ·by_cases h6:ρ≤ -3
       ·clear * - dv dl yl h1 h5 h6;omega
       ·by_cases h7:a≤ 4
        ·by_cases h8:ρ≤ -2
         ·clear * - ht dl pol h7 h8;omega
         ·clear * - hn mh fp yh ez h3 h4 h8; first | lia | omega
        ·clear * - dv hn mh pl yl ez h1 h4 h6 h7; first | lia | omega
      ·by_cases h6:a/2≤ 3
       ·by_cases h7:ρ≤ -3
        ·clear * - ht hn pl hy mi ez h1 h5 h6 h7; first | lia | omega
        ·clear * - hn mh pl yh ez h4 h5 h7; first | lia | omega
       ·by_cases h7:ρ≤ -4
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 2
         ·clear * - dv dl po yl h1 h7 h8;omega
         ·by_cases h9:a/2≤ 5
          ·by_cases h10:ρ≤ -5
           ·clear * - ht dl h9 h10;omega
           ·clear * - ht dv hn mh fp hy ez h1 h8 h10; first | lia | omega
          ·by_cases h10:(a+y+ρ-2*τ)/2≤ 3
           ·clear * - ht dv pol yl h1 h9 h10; first | lia | omega
           ·by_cases h11:a/2≤ 6
            ·clear * - ht hn mh fp hy ez h1 h10 h11; first | lia | omega
            ·by_cases h12:(a+y+ρ-2*τ)/2≤ 4
             ·clear * - ht dv hn mh pl pol yl ez h1 h11 h12; first | lia | omega
             ·clear * - ht dv hn mh fp pol yl ez h1 h12; first | lia | omega
        ·clear * - dv hn mh fp yh ez h1 h5 h6 h7; first | lia | omega
  ·clear * - ha hn mh dl fp hy pol yh eb ez h0 h1; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_2_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439478*(8*a+20*ρ-8*τ)+785866*H-301690*a+243817*y-793626*τ+760781*(if τ=8 then τ else max 0 (τ-4))+551029*φ+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;omega
      ·clear * - hn mh dl hy sharp fee yh eb ez h3 h4 h5; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·clear * - ha dv hn mh pl hy eb h0 h2 h4 h5; first | lia | omega
      ·clear * - ha hn mh dl sharp fee yh eb h0 h4 h5; first | lia | omega
    ·by_cases h4:τ/4≤ 1
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:a/2≤ 1
       ·by_cases h7:ρ≤ 0
        ·clear * - dl h2 h6 h7;omega
        ·by_cases h8:H≤ 1
         ·by_cases h9:a/2≤ 0
          ·clear * - hn mh fp yh eb h2 h3 h9; first | lia | omega
          ·clear * - hn mh fp sharp eb h2 h3 h5 h7 h8 h9; first | lia | omega
         ·by_cases h9:a/2≤ 0
          ·clear * - hn fp yh eb h2 h3 h8 h9; first | lia | omega
          ·by_cases h10:t≤ 2
           ·clear * - hn tt fp eb h2 h3 h8 h9 h10; first | lia | omega
           ·clear * - hn tt fp yh eb h3 h4 h7 h9 h10; first | lia | omega
       ·clear * - dv dl hy no4 h2 h4 h5 h6; first | lia | omega
      ·clear * - hn mh dl fp hy sharp yh eb h2 h5; first | lia | omega
     ·clear * - hn mh dl fp sharp yl yh eb h2 h3 h4; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;omega
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;omega
     ·by_cases h5:a/2≤ 1
      ·clear * - ht hn mh fp hy ez h2 h4 h5; first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 1
       ·by_cases h7:a≤ 4
        ·clear * - ht dv hn mh fp pol ez h2 h4 h5 h7; first | lia | omega
        ·clear * - ht dv pol yl h2 h6 h7;omega
       ·clear * - ht dv hn mh fp hy pol ez h2 h6; first | lia | omega
   ·clear * - hn mh dl fp hy sharp yh eb ez h1 h2; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_3_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439478*(8*a+20*ρ-8*τ)+785866*H-301690*a+243817*y-793626*τ+760781*max 0 (τ-4)+551029*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0≤max 0 (τ-4):=by clear * - ht;omega
 have eb:τ-4≤max 0 (τ-4):=by clear * - ht;omega
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4≤ 0
 ·clear * - dv mh dl pl tr yl ez h0; first | lia | omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -3
  ·by_cases h2:τ/4≤ 1
   ·clear * - dv dl hy tr h0 h1 h2;omega
   ·clear * - mh dl tr fee yh eb h2;omega
  ·by_cases h2:ρ≤ 2
   ·by_cases h3:t≤ 1
    ·clear * - tt mh dl tr tx yh h0 h1 h2 h3; first | lia | omega
    ·clear * - tt fp tr yh eb h0 h1 h3; first | lia | omega
   ·clear * - mh fp tr yh eb h1 h2;omega
set_option maxHeartbeats 3000000 in
theorem c9a_4_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤439478*(8*a+20*ρ-8*τ)+785866*H-301690*a+243817*y-793626*τ+760781*(if τ=8 then τ else max 0 (τ-4))+551029*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have ex0:= (s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.uAeF
 have exterior:=s.uuO
 have bonus:=s.deep rfl
 have four:=s.outsideFour64 rfl jl
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -4
    ·by_cases h4:τ/4≤ 1
     ·clear * - ha dv dl yl h3 h4;omega
     ·by_cases h5:τ/4≤ 2
      ·clear * - dv mh dl p1 p3 fee e8 h3 h4 h5; first | lia | omega
      ·clear * - mh dl p1 p3 fee eb h3 h5; first | lia | omega
    ·by_cases h4:τ/4≤ 1
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -3
      ·by_cases h6:H≤ 0
       ·by_cases h7:a≤ 0
        ·clear * - mh fp p1 ez h0 h2 h3 h7; first | lia | omega
        ·by_cases h8:a/2≤ 0
         ·by_cases h9:ρ≤ 1
          ·clear * - dl h2 h8 h9;omega
          ·clear * - dv mh pl yl ez h4 h7 h9; first | lia | omega
         ·clear * - ha dv mh yl exterior h2 h4 h5 h6 h8; first | lia | omega
       ·by_cases h7:t≤ 1
        ·by_cases h8:ρ≤ 1
         ·clear * - tt dl yl h2 h6 h7 h8;omega
         ·clear * - ha dv fp yh ez h0 h3 h4 h6 h8; first | lia | omega
        ·by_cases h8:a≤ 0
         ·clear * - tt fp p1 ez h0 h2 h3 h7 h8; first | lia | omega
         ·by_cases h9:H≤ 5
          ·by_cases h10:ρ≤ 1
           ·by_cases h11:a/2≤ 0
            ·clear * - dl h2 h10 h11;omega
            ·by_cases h12:a≤ 2
             ·by_cases h13:H≤ 3
              ·by_cases h14:t≤ 2
               ·by_cases h15:ρ≤ 0
                ·clear * - dl h2 h12 h15;omega
                ·clear * - dv tt yl p1 noFour h2 h4 h7 h10 h11 h12 h14 h15;exfalso;apply noFour <;> omega
               ·clear * - dv tt dl h4 h5 h12 h13 h14; first | lia | omega
              ·by_cases h14:ρ≤ 0
               ·clear * - dl h2 h12 h14;omega
               ·clear * - dv fp yh ez h3 h4 h11 h13 h14; first | lia | omega
             ·clear * - dv dl yl h4 h5 h12;omega
           ·clear * - dv tt fp ez h0 h4 h5 h7 h8 h10; first | lia | omega
          ·by_cases h10:a/2≤ 0
           ·clear * - dv dl fp ez h3 h4 h9 h10; first | lia | omega
           ·clear * - dv dl fp yl ez h4 h5 h9 h10; first | lia | omega
      ·by_cases h6:a/2≤ 2
       ·by_cases h7:H≤ 3
        ·by_cases h8:a≤ 4
         ·by_cases h9:H≤ 2
          ·by_cases h10:a/2≤ 1
           ·clear * - mh fp p1 ez h2 h5 h10;omega
           ·clear * - ha dv mh pl yl exterior ez h1 h4 h9 h10; first | lia | omega
          ·by_cases h10:ρ≤ 0
           ·clear * - yh p3 h2 h7 h8 h10;omega
           ·clear * - fp yh ez h2 h5 h9 h10;omega
         ·clear * - dv mh pl yl yh exterior ez h2 h4 h7 h8; first | lia | omega
        ·by_cases h8:ρ≤ -1
         ·clear * - dl h2 h6 h8;omega
         ·by_cases h9:a/2≤ 1
          ·clear * - fp p1 ez h2 h5 h7 h9;omega
          ·by_cases h10:a≤ 4
           ·by_cases h11:H≤ 4
            ·by_cases h12:ρ≤ 0
             ·clear * - dl yl gain ez h2 h4 h7 h8 h9 h10 h11 h12; first | lia | omega
             ·clear * - dv pl yl ez h4 h7 h9 h12; first | lia | omega
            ·by_cases h12:t≤ 4
             ·clear * - tt yl h9 h11 h12;omega
             ·clear * - tt fp p1 ez h2 h4 h5 h8 h9 h12; first | lia | omega
           ·clear * - dv fp yh ez h4 h5 h7 h8 h9 h10; first | lia | omega
       ·by_cases h7:(a+y+ρ-2*τ)/2≤ -2
        ·clear * - dv dl yl h4 h6 h7;omega
        ·by_cases h8:a/2≤ 3
         ·clear * - mh fp yl p1 exterior ez h1 h2 h4 h6 h7 h8; first | lia | omega
         ·clear * - mh dl fp yl exterior ez h1 h2 h4 h7 h8; first | lia | omega
     ·clear * - mh dl fp yl yh exterior eb h0 h1 h3 h4; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:y≤ 0
    ·by_cases h4:a≤ 0
     ·clear * - ht mh fp ez h0 h1 h3 h4; first | lia | omega
     ·by_cases h5:ρ≤ -1
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 0
       ·clear * - dv dl yl h2 h5 h6;omega
       ·by_cases h7:a/2≤ 1
        ·clear * - ht mh fp ez h3 h6 h7;omega
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 1
         ·by_cases h9:a≤ 4
          ·clear * - ha ht dv hn tt mh dl fp pl yl yh p3 ez eb e8 h3 h6 h7 h9; first | lia | omega
          ·clear * - ht dv dl yl ex0 h2 h4 h8 h9; first | lia | omega
         ·clear * - ht dv mh dl fp p3 ez h2 h3 h4 h7 h8; first | lia | omega
      ·clear * - mh fp ez h1 h3 h4 h5;omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·by_cases h5:t≤ 0
      ·clear * - ha tt mh h3 h5;omega
      ·clear * - dv tt dl pl ez h0 h2 h3 h4 h5; first | lia | omega
     ·by_cases h5:a/2≤ 1
      ·by_cases h6:ρ≤ -2
       ·clear * - ht dl h5 h6;omega
       ·by_cases h7:a≤ 2
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 1
         ·by_cases h9:ρ≤ -1
          ·clear * - ht dl h7 h9;omega
          ·clear * - ht mh pl yh ez h0 h4 h9; first | lia | omega
         ·clear * - ht mh pl yh ez h0 h7 h8; first | lia | omega
        ·clear * - dv mh pl ez h2 h3 h6 h7; first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 1
       ·clear * - dv dl h2 h3 h5 h6;omega
       ·by_cases h7:a/2≤ 2
        ·by_cases h8:ρ≤ -2
         ·clear * - ht dl p2 h7 h8;omega
         ·clear * - mh pl yh ez h5 h6 h8;omega
        ·by_cases h8:ρ≤ -3
         ·by_cases h9:(a+y+ρ-2*τ)/2≤ 3
          ·by_cases h10:a/2≤ 3
           ·clear * - ht dl h8 h10;omega
           ·by_cases h11:(a+y+ρ-2*τ)/2≤ 2
            ·clear * - dv dl h2 h3 h10 h11;omega
            ·by_cases h12:a≤ 8
             ·clear * - ht fp yh p3 ez h8 h10 h11 h12; first | lia | omega
             ·by_cases h13:ρ≤ -4
              ·clear * - ht dv dl ex0 h2 h3 h9 h12 h13; first | lia | omega
              ·clear * - mh fp yh ez h2 h11 h12 h13; first | lia | omega
          ·by_cases h10:a/2≤ 5
           ·clear * - ht mh fp yh ez h9 h10;omega
           ·by_cases h11:(a+y+ρ-2*τ)/2≤ 4
            ·by_cases h12:a≤ 12
             ·clear * - ht mh dl fp yh p3 ez h2 h9 h10 h12; first | lia | omega
             ·clear * - ht dv dl fp yh p3 ez h2 h3 h9 h11 h12; first | lia | omega
            ·clear * - ht dv mh dl fp yh p3 ez h2 h9 h11; first | lia | omega
         ·clear * - dv mh fp yh ez h2 h6 h7 h8; first | lia | omega
   ·clear * - mh dl fp yl yh exterior ez h1 h2; first | lia | omega
theorem cert9a_u9 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik ⟨439478,785866,-301690,243817,-793626,760781,551029⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_1_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_2_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_3_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_4_u9 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

set_option maxHeartbeats 3800000
theorem c9a_0_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤438500*(8*a+20*ρ-8*τ)+792837*H-300837*a+242252*y-760000*τ+767752*max 0 (τ-4)+558000*φ+8990289:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have fee74:=uAB0 s j dv (by omega) (by omega) (by split_ifs at hy <;>omega) (by split_ifs at hy <;>omega) pl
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
 clear * - fee74 big ha ht mh hy pol pl; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_1_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤438500*(8*a+20*ρ-8*τ)+792837*H-300837*a+242252*y-760000*τ+767752*(if τ=8 then τ else max 0 (τ-4))+558000*φ+4494195:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:(a+y+ρ-2*τ)/2≤ -1
 ·by_cases h1:τ/4≤ 0
  ·clear * - ha dv dl yl h0 h1;omega
  ·by_cases h2:(a+y+ρ-2*τ)/2≤ -3
   ·by_cases h3:a/2≤ -1
    ·clear * - ha h3;omega
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:a≤ 0
      ·clear * - dl h1 h4 h5;omega
      ·by_cases h6:τ/4≤ 1
       ·by_cases h7:t≤ 1
        ·by_cases h8:ρ≤ 0
         ·clear * - dv dl hy h1 h2 h6 h8;omega
         ·clear * - dv tt hy mi yl h2 h4 h5 h6 h7 h8; first | lia | omega
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ -4
         ·clear * - dv dl yl h5 h6 h8;omega
         ·by_cases h9:a/2≤ 0
          ·by_cases h10:ρ≤ 0
           ·clear * - dl h1 h9 h10;omega
           ·clear * - dv hn tt fp yh eb h5 h6 h7 h10; first | lia | omega
          ·clear * - dv dl hy h1 h2 h6 h9;omega
       ·clear * - hn mh dl hy pol fee yh eb h2 h4 h6; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·clear * - ha dv hn mh pl yl eb h3 h4 h5; first | lia | omega
      ·by_cases h6:τ/4≤ 2
       ·clear * - dv hn mh dl fee yh e8 h4 h5 h6; first | lia | omega
       ·clear * - ha hn mh dl pl hy pol fee yh eb h6; first | lia | omega
   ·by_cases h3:τ/4≤ 1
    ·by_cases h4:a/2≤ 0
     ·clear * - hn mh fp yh eb h1 h2 h4; first | lia | omega
     ·by_cases h5:a≤ 2
      ·clear * - hn mh pl yh eb h1 h2 h4 h5; first | lia | omega
      ·by_cases h6:H≤ 1
       ·by_cases h7:ρ≤ 0
        ·clear * - hn mh pl fp pol yl yh eb h1 h2 h6 h7; first | lia | omega
        ·clear * - dv hn mh pl yl eb h3 h5 h7; first | lia | omega
       ·by_cases h7:ρ≤ 0
        ·by_cases h8:a/2≤ 1
         ·clear * - dl fp po pay yh eb h1 h2 h5 h6 h7 h8; first | lia | omega
         ·by_cases h9:(a+y+ρ-2*τ)/2≤ -2
          ·by_cases h10:a≤ 4
           ·by_cases h11:ρ≤ -1
            ·clear * - dl h1 h10 h11;omega
            ·clear * - hn fp yh eb h2 h3 h6 h8 h11; first | lia | omega
           ·clear * - dv dl hy h1 h3 h9 h10;omega
          ·clear * - hn dl fp pol pay yl yh eb h1 h5 h6 h9; first | lia | omega
        ·clear * - dv hn pl yl eb h3 h5 h6 h7; first | lia | omega
    ·clear * - hn mh dl fp pol yl yh eb h2 h3; first | lia | omega
 ·by_cases h1:τ/4≤ 0
  ·by_cases h2:a/2≤ -1
   ·clear * - ha h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·by_cases h5:a/2≤ 0
      ·clear * - ht dl h4 h5;omega
      ·by_cases h6:a≤ 2
       ·by_cases h7:ρ≤ -2
        ·clear * - ht dl h6 h7;omega
        ·clear * - dv hn mh fp yh ez h0 h1 h5 h7; first | lia | omega
       ·clear * - dv dl yl h1 h3 h6;omega
     ·clear * - ha dv hn mh fp ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:a/2≤ 1
     ·clear * - ht hn mh fp hy ez h1 h3 h4; first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ 1
      ·by_cases h6:ρ≤ -3
       ·clear * - dv dl yl h1 h5 h6;omega
       ·by_cases h7:a≤ 4
        ·by_cases h8:ρ≤ -2
         ·clear * - ht dl pol h7 h8;omega
         ·clear * - hn mh fp yh ez h3 h4 h8; first | lia | omega
        ·clear * - dv hn mh pl yl ez h1 h4 h6 h7; first | lia | omega
      ·by_cases h6:a/2≤ 3
       ·by_cases h7:ρ≤ -3
        ·clear * - ht hn pl hy mi ez h1 h5 h6 h7; first | lia | omega
        ·clear * - hn mh pl yh ez h4 h5 h7; first | lia | omega
       ·by_cases h7:ρ≤ -4
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 2
         ·clear * - dv dl po yl h1 h7 h8;omega
         ·by_cases h9:a/2≤ 5
          ·by_cases h10:ρ≤ -5
           ·clear * - ht dl h9 h10;omega
           ·clear * - ht dv hn mh fp hy ez h1 h8 h10; first | lia | omega
          ·by_cases h10:(a+y+ρ-2*τ)/2≤ 3
           ·clear * - ht dv pol yl h1 h9 h10; first | lia | omega
           ·by_cases h11:a/2≤ 6
            ·clear * - ht hn mh fp hy ez h1 h10 h11; first | lia | omega
            ·by_cases h12:(a+y+ρ-2*τ)/2≤ 4
             ·clear * - ht dv hn mh pl pol yl ez h1 h11 h12; first | lia | omega
             ·clear * - ht dv hn mh fp pol yl ez h1 h12; first | lia | omega
        ·clear * - dv hn mh fp yh ez h1 h5 h6 h7; first | lia | omega
  ·clear * - ha hn mh dl fp hy pol yh eb ez h0 h1; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_2_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤438500*(8*a+20*ρ-8*τ)+792837*H-300837*a+242252*y-760000*τ+767752*(if τ=8 then τ else max 0 (τ-4))+558000*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -3
    ·by_cases h4:ρ≤ 1
     ·by_cases h5:τ/4≤ 1
      ·clear * - dv dl hy h2 h3 h4 h5;omega
      ·clear * - hn mh dl hy sharp fee yh eb ez h3 h4 h5; first | lia | omega
     ·by_cases h5:τ/4≤ 1
      ·clear * - ha dv hn mh pl hy eb h0 h2 h4 h5; first | lia | omega
      ·clear * - ha hn mh dl sharp fee yh eb h0 h4 h5; first | lia | omega
    ·by_cases h4:τ/4≤ 1
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -2
      ·by_cases h6:a/2≤ 1
       ·by_cases h7:ρ≤ 0
        ·clear * - dl h2 h6 h7;omega
        ·by_cases h8:H≤ 1
         ·by_cases h9:a/2≤ 0
          ·clear * - hn mh fp yh eb h2 h3 h9; first | lia | omega
          ·clear * - hn mh fp sharp eb h2 h3 h5 h7 h8 h9; first | lia | omega
         ·by_cases h9:a/2≤ 0
          ·clear * - hn fp yh eb h2 h3 h8 h9; first | lia | omega
          ·by_cases h10:t≤ 2
           ·clear * - hn tt fp eb h2 h3 h8 h9 h10; first | lia | omega
           ·clear * - hn tt fp yh eb h3 h4 h7 h9 h10; first | lia | omega
       ·clear * - dv dl hy no4 h2 h4 h5 h6; first | lia | omega
      ·clear * - hn mh dl fp hy sharp yh eb h2 h5; first | lia | omega
     ·clear * - hn mh dl fp sharp yl yh eb h2 h3 h4; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:a/2≤ 0
    ·by_cases h4:ρ≤ -1
     ·clear * - ht dl h3 h4;omega
     ·clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·clear * - dv dl yl h2 h3 h4;omega
     ·by_cases h5:a/2≤ 1
      ·clear * - ht hn mh fp hy ez h2 h4 h5; first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 1
       ·by_cases h7:a≤ 4
        ·clear * - ht dv hn mh fp pol ez h2 h4 h5 h7; first | lia | omega
        ·clear * - ht dv pol yl h2 h6 h7;omega
       ·clear * - ht dv hn mh fp hy pol ez h2 h6; first | lia | omega
   ·clear * - hn mh dl fp hy sharp yh eb ez h1 h2; first | lia | omega
set_option maxHeartbeats 3000000 in
theorem c9a_3_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤438500*(8*a+20*ρ-8*τ)+792837*H-300837*a+242252*y-760000*τ+767752*max 0 (τ-4)+558000*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0≤y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y≤1:=by clear * - hy;split_ifs at hy <;> omega
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0≤max 0 (τ-4):=by clear * - ht;omega
 have eb:τ-4≤max 0 (τ-4):=by clear * - ht;omega
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4≤ 0
 ·clear * - dv mh dl pl tr yl ez h0; first | lia | omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -3
  ·by_cases h2:τ/4≤ 1
   ·clear * - dv dl hy tr h0 h1 h2;omega
   ·clear * - mh dl tr fee yh eb h2;omega
  ·by_cases h2:ρ≤ 2
   ·by_cases h3:t≤ 1
    ·clear * - tt mh dl tr tx yh h0 h1 h2 h3; first | lia | omega
    ·clear * - tt fp tr yh eb h0 h1 h3; first | lia | omega
   ·clear * - mh fp tr yh eb h1 h2;omega
set_option maxHeartbeats 3000000 in
theorem c9a_4_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)≤438500*(8*a+20*ρ-8*τ)+792837*H-300837*a+242252*y-760000*τ+767752*(if τ=8 then τ else max 0 (τ-4))+558000*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1≤ φ :=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have fp:=floor.a jl
 have fee:=uAB0 s jl dv (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have ex0:= (s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.uAeF
 have exterior:=s.uuO
 have bonus:=s.deep rfl
 have four:=s.outsideFour64 rfl jl
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4≤(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8→τ≤(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2≤ -1
 ·clear * - ha h0;omega
 ·by_cases h1:(a+y+ρ-2*τ)/2≤ -1
  ·by_cases h2:τ/4≤ 0
   ·clear * - ha dv dl yl h1 h2;omega
   ·by_cases h3:(a+y+ρ-2*τ)/2≤ -4
    ·by_cases h4:τ/4≤ 1
     ·clear * - ha dv dl yl h3 h4;omega
     ·by_cases h5:τ/4≤ 2
      ·clear * - dv mh dl p1 p3 fee e8 h3 h4 h5; first | lia | omega
      ·clear * - mh dl p1 p3 fee eb h3 h5; first | lia | omega
    ·by_cases h4:τ/4≤ 1
     ·by_cases h5:(a+y+ρ-2*τ)/2≤ -3
      ·by_cases h6:H≤ 0
       ·by_cases h7:a≤ 0
        ·clear * - mh fp p1 ez h0 h2 h3 h7; first | lia | omega
        ·by_cases h8:a/2≤ 0
         ·by_cases h9:ρ≤ 1
          ·clear * - dl h2 h8 h9;omega
          ·clear * - dv mh pl yl ez h4 h7 h9; first | lia | omega
         ·clear * - ha dv mh yl exterior h2 h4 h5 h6 h8; first | lia | omega
       ·by_cases h7:t≤ 1
        ·by_cases h8:ρ≤ 1
         ·clear * - tt dl yl h2 h6 h7 h8;omega
         ·clear * - ha dv fp yh ez h0 h3 h4 h6 h8; first | lia | omega
        ·by_cases h8:a≤ 0
         ·clear * - tt fp p1 ez h0 h2 h3 h7 h8; first | lia | omega
         ·by_cases h9:H≤ 5
          ·by_cases h10:ρ≤ 1
           ·by_cases h11:a/2≤ 0
            ·clear * - dl h2 h10 h11;omega
            ·by_cases h12:a≤ 2
             ·by_cases h13:H≤ 3
              ·by_cases h14:t≤ 2
               ·by_cases h15:ρ≤ 0
                ·clear * - dl h2 h12 h15;omega
                ·clear * - dv tt yl p1 noFour h2 h4 h7 h10 h11 h12 h14 h15;exfalso;apply noFour <;> omega
               ·clear * - dv tt dl h4 h5 h12 h13 h14; first | lia | omega
              ·by_cases h14:ρ≤ 0
               ·clear * - dl h2 h12 h14;omega
               ·clear * - dv fp yh ez h3 h4 h11 h13 h14; first | lia | omega
             ·clear * - dv dl yl h4 h5 h12;omega
           ·clear * - dv tt fp ez h0 h4 h5 h7 h8 h10; first | lia | omega
          ·by_cases h10:a/2≤ 0
           ·clear * - dv dl fp ez h3 h4 h9 h10; first | lia | omega
           ·clear * - dv dl fp yl ez h4 h5 h9 h10; first | lia | omega
      ·by_cases h6:a/2≤ 2
       ·by_cases h7:H≤ 3
        ·by_cases h8:a≤ 4
         ·by_cases h9:H≤ 2
          ·by_cases h10:a/2≤ 1
           ·clear * - mh fp p1 ez h2 h5 h10;omega
           ·clear * - ha dv mh pl yl exterior ez h1 h4 h9 h10; first | lia | omega
          ·by_cases h10:ρ≤ 0
           ·clear * - yh p3 h2 h7 h8 h10;omega
           ·clear * - fp yh ez h2 h5 h9 h10;omega
         ·clear * - dv mh pl yl yh exterior ez h2 h4 h7 h8; first | lia | omega
        ·by_cases h8:ρ≤ -1
         ·clear * - dl h2 h6 h8;omega
         ·by_cases h9:a/2≤ 1
          ·clear * - fp p1 ez h2 h5 h7 h9;omega
          ·by_cases h10:a≤ 4
           ·by_cases h11:H≤ 4
            ·by_cases h12:ρ≤ 0
             ·clear * - dl yl gain ez h2 h4 h7 h8 h9 h10 h11 h12; first | lia | omega
             ·clear * - dv pl yl ez h4 h7 h9 h12; first | lia | omega
            ·by_cases h12:t≤ 4
             ·clear * - tt yl h9 h11 h12;omega
             ·clear * - tt fp p1 ez h2 h4 h5 h8 h9 h12; first | lia | omega
           ·clear * - dv fp yh ez h4 h5 h7 h8 h9 h10; first | lia | omega
       ·by_cases h7:(a+y+ρ-2*τ)/2≤ -2
        ·clear * - dv dl yl h4 h6 h7;omega
        ·by_cases h8:a/2≤ 3
         ·clear * - mh fp yl p1 exterior ez h1 h2 h4 h6 h7 h8; first | lia | omega
         ·clear * - mh dl fp yl exterior ez h1 h2 h4 h7 h8; first | lia | omega
     ·clear * - mh dl fp yl yh exterior eb h0 h1 h3 h4; first | lia | omega
  ·by_cases h2:τ/4≤ 0
   ·by_cases h3:y≤ 0
    ·by_cases h4:a≤ 0
     ·clear * - ht mh fp ez h0 h1 h3 h4; first | lia | omega
     ·by_cases h5:ρ≤ -1
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 0
       ·clear * - dv dl yl h2 h5 h6;omega
       ·by_cases h7:a/2≤ 1
        ·clear * - ht mh fp ez h3 h6 h7;omega
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 1
         ·by_cases h9:a≤ 4
          ·clear * - ht mh fp p3 ez h3 h6 h7 h9; first | lia | omega
          ·clear * - ht dv dl yl ex0 h2 h4 h8 h9; first | lia | omega
         ·clear * - ht dv mh dl fp p3 ez h2 h3 h4 h7 h8; first | lia | omega
      ·clear * - mh fp ez h1 h3 h4 h5;omega
    ·by_cases h4:(a+y+ρ-2*τ)/2≤ 0
     ·by_cases h5:t≤ 0
      ·clear * - ha tt mh h3 h5;omega
      ·clear * - dv tt dl pl ez h0 h2 h3 h4 h5; first | lia | omega
     ·by_cases h5:a/2≤ 1
      ·by_cases h6:ρ≤ -2
       ·clear * - ht dl h5 h6;omega
       ·by_cases h7:a≤ 2
        ·by_cases h8:(a+y+ρ-2*τ)/2≤ 1
         ·by_cases h9:ρ≤ -1
          ·clear * - ht dl h7 h9;omega
          ·clear * - ht mh pl yh ez h0 h4 h9; first | lia | omega
         ·clear * - ht mh pl yh ez h0 h7 h8; first | lia | omega
        ·clear * - dv mh pl ez h2 h3 h6 h7; first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2≤ 1
       ·clear * - dv dl h2 h3 h5 h6;omega
       ·by_cases h7:a/2≤ 2
        ·by_cases h8:ρ≤ -2
         ·clear * - ht dl p2 h7 h8;omega
         ·clear * - mh pl yh ez h5 h6 h8;omega
        ·by_cases h8:ρ≤ -3
         ·by_cases h9:(a+y+ρ-2*τ)/2≤ 3
          ·by_cases h10:a/2≤ 3
           ·clear * - ht dl h8 h10;omega
           ·by_cases h11:(a+y+ρ-2*τ)/2≤ 2
            ·clear * - dv dl h2 h3 h10 h11;omega
            ·by_cases h12:a≤ 8
             ·clear * - ht fp yh p3 ez h8 h10 h11 h12; first | lia | omega
             ·by_cases h13:ρ≤ -4
              ·clear * - ht dv dl ex0 h2 h3 h9 h12 h13; first | lia | omega
              ·clear * - mh fp yh ez h2 h11 h12 h13; first | lia | omega
          ·by_cases h10:a/2≤ 5
           ·clear * - ht mh fp yh ez h9 h10;omega
           ·by_cases h11:(a+y+ρ-2*τ)/2≤ 4
            ·by_cases h12:a≤ 12
             ·clear * - ht mh dl fp yh p3 ez h2 h9 h10 h12; first | lia | omega
             ·clear * - ht dv dl fp yh p3 ez h2 h3 h9 h11 h12; first | lia | omega
            ·clear * - ht dv mh dl fp yh p3 ez h2 h9 h11; first | lia | omega
         ·clear * - dv mh fp yh ez h2 h6 h7 h8; first | lia | omega
   ·clear * - mh dl fp yl yh exterior ez h1 h2; first | lia | omega
theorem cert9a_uR {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 uik ⟨438500,792837,-300837,242252,-760000,767752,558000⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_1_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_2_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_3_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=c9a_4_uR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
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
theorem uBWF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*max 0 (τ-4)+412651*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem uBWG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ+4494195+242886*i:=by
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
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; first | lia | omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; first | lia | omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; first | lia | omega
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
 clear * - hn pay big ha ht mh hy pol pl; first | lia | omega
theorem uBWH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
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
     first | lia | omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.umi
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
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; first | lia | omega
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem uBWI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*max 0 (τ-4)+412651*φ-4447079:=by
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
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> first | lia | omega
theorem uBWJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=usw s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold ufA at c
      omega
     ·have c:=law.two h2
      unfold fee64 ufA root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> first | lia | omega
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
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    first | lia | omega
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
theorem uBYP {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=1):
 uik ⟨447983,640127,-223991,340790,-725624,791581,412651⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWF row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWG row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWH row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWI row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWJ row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uBWK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*max 0 (τ-4)+408433*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem uBWL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ+4494195+0*i:=by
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
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; first | lia | omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; first | lia | omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; first | lia | omega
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
 clear * - hn pay big ha ht mh hy pol pl; first | lia | omega
theorem uBWM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ+0*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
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
     first | lia | omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.umi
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
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; first | lia | omega
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem uBWN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*max 0 (τ-4)+408433*φ-4447079:=by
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
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> first | lia | omega
theorem uBWO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=1):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=usw s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold ufA at c
      omega
     ·have c:=law.two h2
      unfold fee64 ufA root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> first | lia | omega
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
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    first | lia | omega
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
theorem uBYQ {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=1):
 uik ⟨442037,684721,-221017,333221,-731478,801000,408433⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWK row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWL row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWM row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWN row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWO row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uBWP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*max 0 (τ-4)+412651*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem uBWQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ+4494195+242886*i:=by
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
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; first | lia | omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; first | lia | omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; first | lia | omega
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
 clear * - hn pay big ha ht mh hy pol pl; first | lia | omega
theorem uBWR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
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
     first | lia | omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.umi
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
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; first | lia | omega
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem uBWS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*max 0 (τ-4)+412651*φ-4447079:=by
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
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> first | lia | omega
theorem uBWT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤447983*(8*a+20*ρ-8*τ)+640127*H-223991*a+340790*y-725624*τ+791581*(if τ=8 then τ else max 0 (τ-4))+412651*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=usw s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold ufA at c
      omega
     ·have c:=law.two h2
      unfold fee64 ufA root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> first | lia | omega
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
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    first | lia | omega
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
theorem uBYR {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=2):
 uik ⟨447983,640127,-223991,340790,-725624,791581,412651⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWP row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWQ row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWR row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWS row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWT row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uBWU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*max 0 (τ-4)+408433*φ+8990289:=by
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
 clear * - big ha ht mh hy pol pl; first | lia | omega
theorem uBWV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ+4494195+0*i:=by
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
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy; first | lia | omega
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small; first | lia | omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;omega
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hh dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2; first | lia | omega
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
 clear * - hn pay big ha ht mh hy pol pl; first | lia | omega
theorem uBWW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ+0*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - hn pay ha hi tt hpos dv faz fs bpar bsl; first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2; first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy; first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8≤τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4≤4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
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
     first | lia | omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn pay de5;omega
   have more:=s.umi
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
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;omega
   rw[max_eq_right (by omega)]
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6; first | lia | omega
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem uBWX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*max 0 (τ-4)+408433*φ-4447079:=by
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
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - h12 even70 d yp tt mh pl dv par fe
 by_cases hi70:24≤τ
 ·omega
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> first | lia | omega
theorem uBWY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2) (step:l=2):
 441041*(a%2)≤442037*(8*a+20*ρ-8*τ)+684721*H-221017*a+333221*y-731478*τ+801000*(if τ=8 then τ else max 0 (τ-4))+408433*φ:=by
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12≤τ
   ·have fee:=usw s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have tie71:τ=12→a=2→t=2→4≤φ:=by
     intro e p v
     have law:=s.law64 (by omega) (by omega)
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by omega)
      unfold ufA at c
      omega
     ·have c:=law.two h2
      unfold fee64 ufA root1 at c
      omega
    clear * - fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24≤τ
    ·omega
    rcases (show τ=12∨τ=16∨τ=20 by clear * - h big dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6≤a <;> first | lia | omega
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
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12≤τ:=by omega
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv dozen71 tt yy pl az pol
    first | lia | omega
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
theorem uBYS {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2) (step:l=2):
 uik ⟨442037,684721,-221017,333221,-731478,801000,408433⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 ·have c:=uBWU row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWV row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWW row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWX row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 ·have c:=uBWY row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega

theorem uCgM {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid un9 4309428 W n0 n1 v den E i m:=by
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
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid upR 4267734 W n0 n1 v den E i m:=by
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
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 paid74 W n0 n1 v den E i m:=by
 exact paid74.pair (uCgM b invoice level jl infty) (uCgN b invoice level jl infty)
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal10bStep63
