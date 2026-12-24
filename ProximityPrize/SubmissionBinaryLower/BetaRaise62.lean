import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6800
set_option maxHeartbeats 3000000

theorem Site.outFresh62 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    (0<τ→4*a≤8*a+20*ρ-8*τ+4*H∨a+16*τ≤8*a+20*ρ-8*τ) ∧
    (τ=4→a=2→ρ=1→H≠2):=by
 obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
 have con:=B.middle_wronskian_contact
 have eq:=B.wronskian_order
 have alt:=B.minimum_alternative
 have ha:=s.ha
 have mh:=s.mid (by decide)
 have par:=B.leading_parity
 have sy:=B.source_unit_at_denominator_root
 constructor
 ·intro gt
  have h:=sy gt
  clear * - h con eq alt ha mh gt
  rcases alt with z|z|z<;>omega
 intro eτ ea er eh
 have h:=sy (by omega)
 clear * - h con eq alt par eτ ea er eh
 rcases alt with z|z|z<;>omega
section
theorem otherEarly63_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤1):
 524716*(a%2)≤438800*(8*a+20*ρ-8*τ)+708900*H-219300*a+226100*y-667100*τ+1114200*max 0 (τ-4)+355500*φ+8602448:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→t%2=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring (liaSteps:=3500)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherEarly63_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤1):
 524716*(a%2)≤438800*(8*a+20*ρ-8*τ)+708900*H-219300*a+226100*y-667100*τ+1114200*max 0 (τ-4)+355500*φ+4300472:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have fresh1:=s.fresh1 rfl
 have pay:=s.one rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→t%2=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
     subst a;clear * - ha tt hpos hh dv pl par hy
     by_cases hz:z=0
     · subst z;by_cases h4:t=4 <;> omega
     omega
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   clear * - ha hi tt hh dv pl
   grind -ring (liaSteps:=3500)
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv pl hy pol f1 de2
   by_cases small:τ=4
   · subst τ;by_cases zer:z=0 <;> omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherEarly63_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤1):
 524716*(a%2)≤438800*(8*a+20*ρ-8*τ)+708900*H-219300*a+226100*y-667100*τ+1114200*max 0 (τ-4)+355500*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have frsh:=s.fresh rfl
 have pay:=s.two rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→t%2=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring (liaSteps:=3500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   clear * - ha hi tt hpos dv pl
   grind -ring (liaSteps:=3500)
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;have :=mi rfl de4;grind -ring (liaSteps:=3500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   clear * - ha hi tt mh pol dv pl de4
   grind -ring (liaSteps:=3500)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring (liaSteps:=3500)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherEarly63_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤1):
 524716*(a%2)≤438800*(8*a+20*ρ-8*τ)+708900*H-219300*a+226100*y-667100*τ+1114200*max 0 (τ-4)+355500*φ-4273580:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→t%2=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring (liaSteps:=3500)
theorem otherEarly63_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤1):
 524716*(a%2)≤438800*(8*a+20*ρ-8*τ)+708900*H-219300*a+226100*y-667100*τ+1114200*max 0 (τ-4)+355500*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨sharp,missing⟩:=s.outFresh62
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→t%2=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   by_cases at0:τ=0
   · subst τ
     clear * - ha mh tt yl yh pol pl par
     by_cases hz:z=0
     · subst z;omega
     omega
   have gt:0<τ:=by omega
   have unit:=yu gt
   obtain ⟨lo,odd⟩:=pos gt de3
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z
       have paid:H=4→2≤φ:=fun e=>gain rfl (by decide) (by decide) e (by omega)
       clear * - tt unit lo pl paid
       omega
     clear * - ha lo pl unit hz
     omega
   have hi:8≤τ:=by omega
   clear * - ha tt unit lo odd pl par hi dv
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;have bad:=odd (by decide);omega
     omega
   omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring (liaSteps:=3500)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring (liaSteps:=3500)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl sharp dv;omega
end
section
theorem certOtherEarly63 {h:ℤ} {l:ℕ} (level:h=4) (jl:l≤1):
 Check ⟨438800,708900,-219300,226100,-667100,1114200,355500⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=otherEarly63_0 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherEarly63_1 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherEarly63_2 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherEarly63_3 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherEarly63_4 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
end
section
theorem otherLate63_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=2):
 524716*(a%2)≤444200*(8*a+20*ρ-8*τ)+668400*H-222000*a+267100*y-623900*τ+824500*max 0 (τ-4)+355500*φ+8602448:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have evenZ:=f.az (by omega)
 have evenT:=f.sz (by omega)
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a
   clear * - ha mh ht dv pl hy pol
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z;omega
     omega
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherLate63_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=2):
 524716*(a%2)≤444200*(8*a+20*ρ-8*τ)+668400*H-222000*a+267100*y-623900*τ+824500*max 0 (τ-4)+355500*φ+4300472:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have fresh1:=s.fresh1 rfl
 have pay:=s.one rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have evenZ:=f.az (by omega)
 have evenT:=f.sz (by omega)
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
     subst a;clear * - ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   clear * - ha hi tt hh dv pl
   grind -ring (liaSteps:=3500)
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   clear * - ha ht tt mh dv pl hy pol f1 de2
   by_cases small:τ=4
   · subst τ;by_cases zer:z=0 <;> omega
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;omega
     omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherLate63_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=2):
 524716*(a%2)≤444200*(8*a+20*ρ-8*τ)+668400*H-222000*a+267100*y-623900*τ+824500*max 0 (τ-4)+355500*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have frsh:=s.fresh rfl
 have pay:=s.two rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have evenZ:=f.az (by omega)
 have evenT:=f.sz (by omega)
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring (liaSteps:=3500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have neg:=b.par (by omega)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   clear * - ha hi tt hpos dv pl neg
   grind -ring (liaSteps:=3500)
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;have :=mi rfl de4;grind -ring (liaSteps:=3500)
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   clear * - ha hi tt mh pol dv pl evenZ evenT
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;omega
     omega
   by_cases at12:τ=12
   · subst τ
     by_cases hz:z=2
     · subst z;omega
     omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a
   clear * - ha ht dv mh pl hy tt pol tr
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z;omega
     omega
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;omega
     omega
   omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a
   clear * - ha ht dv mh pl hy tt pol
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z;omega
     omega
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh hy pol pl;omega
theorem otherLate63_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=2):
 524716*(a%2)≤444200*(8*a+20*ρ-8*τ)+668400*H-222000*a+267100*y-623900*τ+824500*max 0 (τ-4)+355500*φ-4273580:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have evenZ:=f.az (by omega)
 have evenT:=f.sz (by omega)
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring (liaSteps:=3500)
theorem otherLate63_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=2):
 524716*(a%2)≤444200*(8*a+20*ρ-8*τ)+668400*H-222000*a+267100*y-623900*τ+824500*max 0 (τ-4)+355500*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨sharp,missing⟩:=s.outFresh62
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have evenZ:=f.az (by omega)
 have evenT:=f.sz (by omega)
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   by_cases at0:τ=0
   · subst τ
     clear * - ha mh tt yl yh pol pl par
     by_cases hz:z=0
     · subst z
       by_cases zero:t=0
       · subst t
         have yy:y=0:=by omega
         subst y
         have fee:=par (by decide) (by decide)
         clear * - mh fee
         omega
       clear * - mh tt pl yl yh zero
       omega
     omega
   have gt:0<τ:=by omega
   have unit:=yu gt
   obtain ⟨lo,odd⟩:=pos gt de3
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z
       have paid:H=4→2≤φ:=fun e=>gain rfl (by decide) (by decide) e (by omega)
       clear * - tt unit lo pl paid
       omega
     clear * - ha lo pl unit hz
     omega
   have hi:8≤τ:=by omega
   clear * - ha tt unit lo odd pl par hi dv
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;have bad:=odd (by decide);omega
     omega
   by_cases at12:τ=12
   · subst τ
     by_cases hz:z=2
     · subst z;by_cases near:H=2 <;> omega
     omega
   by_cases at16:τ=16
   · subst τ
     by_cases hz:z=3
     · subst z;have bad:=odd (by decide);omega
     omega
   by_cases at20:τ=20
   · subst τ
     by_cases hz:z=4
     · subst z;omega
     omega
   omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases at0:τ=0
   · subst τ
     clear * - ha mh pl yl yh pol
     by_cases hz:z= -1
     · subst z;omega
     omega
   have gt:0<τ:=by omega
   have unit:=yu gt
   have lo:=sharp gt
   clear * - ha tt mh unit lo pl evenT gt dv tr1 missing
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z;omega
     omega
   by_cases at8:τ=8
   · subst τ
     by_cases hz:z=1
     · subst z;omega
     omega
   by_cases at12:τ=12
   · subst τ
     by_cases hz:z=2
     · subst z;omega
     omega
   omega
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a
   clear * - ha ht mh yl yh yu dv pl pol sharp
   by_cases at4:τ=4
   · subst τ
     by_cases hz:z=0
     · subst z;omega
     omega
   omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring (liaSteps:=3500)
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl sharp dv;omega
end
section
theorem certOtherLate63 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=2):
 Check ⟨444200,668400,-222000,267100,-623900,824500,355500⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h;have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 interval_cases k
 ·have c:=otherLate63_0 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherLate63_1 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherLate63_2 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherLate63_3 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=otherLate63_4 row dv jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
end
theorem pay9new {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l≤2) (infty:A+4*R≤W-4):
 Rate.paid cross 4177400 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 by_cases young:l≤1
 ·have data:=invoice _ _ (certOtherEarly63 level young)
  simp only[Rate.total,Mix.eval] at data
  linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 have data:=invoice _ _ (certOtherLate63 level (by omega))
 simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem pay10new {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid cross 4177400 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 by_cases young:l≤1
 ·have data:=invoice _ _ (certOtherEarly63 level young)
  simp only[Rate.total,Mix.eval] at data
  linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 have data:=invoice _ _ (certOtherLate63 level (by omega))
 simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
