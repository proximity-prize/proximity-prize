import ProximityPrize.SubmissionBinaryLower.BetaRate60n9
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
section
theorem c0_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤463500*(8*a+20*ρ-8*τ)+477868*H-185868*a+347724*y-291100*τ+430550*max 0 (τ-4)+7075800+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c0_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤463500*(8*a+20*ρ-8*τ)+477868*H-185868*a+347724*y-291100*τ+430550*max 0 (τ-4)+3489276+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 have hit:=s.hit rfl
 grind -ring
theorem c0_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)+(if 1≤a then 95144 else 0)≤463500*(8*a+20*ρ-8*τ)+477868*H-185868*a+347724*y-291100*τ+430550*max 0 (τ-4)+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have pay:=s.two rfl
 grind -ring
theorem c0_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤463500*(8*a+20*ρ-8*τ)+477868*H-185868*a+347724*y-291100*τ+430550*max 0 (τ-4)-3672424+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 grind -ring
theorem c0_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤463500*(8*a+20*ρ-8*τ)+477868*H-185868*a+347724*y-291100*τ+430550*max 0 (τ-4):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 grind -ring
end
section
theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤ l∧l≤4):
 Check ⟨463500,477868,-185868,347724,-291100,430550,0⟩ (low true) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 interval_cases k
 ·have c:=c0_0 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c0_1 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c0_2 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c0_3 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c0_4 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤ l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid (low true) 3999000 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c1_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤469436*(8*a+20*ρ-8*τ)+418502*H-173990*a+407090*y-243612*τ+371190*max 0 (τ-4)+7075800+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c1_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤469436*(8*a+20*ρ-8*τ)+418502*H-173990*a+407090*y-243612*τ+371190*max 0 (τ-4)+3489276+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 have hit:=s.hit rfl
 grind -ring
theorem c1_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)+(if 1≤a then 95144 else 0)≤469436*(8*a+20*ρ-8*τ)+418502*H-173990*a+407090*y-243612*τ+371190*max 0 (τ-4)+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have pay:=s.two rfl
 grind -ring
theorem c1_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤469436*(8*a+20*ρ-8*τ)+418502*H-173990*a+407090*y-243612*τ+371190*max 0 (τ-4)-3672424+70356*i+461240*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 grind -ring
theorem c1_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤ l∧l≤4):
 850064*(a%2)≤469436*(8*a+20*ρ-8*τ)+418502*H-173990*a+407090*y-243612*τ+371190*max 0 (τ-4):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 grind -ring
end
section
theorem cert1 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤ l∧l≤4):
 Check ⟨469436,418502,-173990,407090,-243612,371190,0⟩ (low true) h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 interval_cases k
 ·have c:=c1_0 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c1_1 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c1_2 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c1_3 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c1_4 row dv jl
  simp[low,Rate.pen,Rate.node,Mix.eval]
  omega
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤ l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid (low true) 3999000 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert1 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c10_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤464382*(8*a+20*ρ-8*τ)+469570*H-184626*a+354674*y-434944*τ+656298*max 0 (τ-4)+300000*φ+8602448:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a
   grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ
   have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl
 omega
theorem c10_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤464382*(8*a+20*ρ-8*τ)+469570*H-184626*a+354674*y-434944*τ+656298*max 0 (τ-4)+300000*φ+4300472:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ
   have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   obtain ⟨hpos,hh⟩:=pos de1
   clear * - ha tt hpos hh dv pl par hy
   by_cases small:τ=4
   · subst τ;omega
   omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a
   have f1:=first de2
   clear * - ha ht tt mh dv pl hy pol f1 de2
   by_cases small:τ=4
   · subst τ;omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 clear * - big ha ht mh hy pol pl
 omega
theorem c10_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤464382*(8*a+20*ρ-8*τ)+469570*H-184626*a+354674*y-434944*τ+656298*max 0 (τ-4)+300000*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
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
 · rw[de5]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ
   have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a
   grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a
   grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh hy pol pl
 omega
theorem c10_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤464382*(8*a+20*ρ-8*τ)+469570*H-184626*a+354674*y-434944*τ+656298*max 0 (τ-4)+300000*φ-4273580:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring
theorem c10_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l≤2):
 524716*(a%2)≤464382*(8*a+20*ρ-8*τ)+469570*H-184626*a+354674*y-434944*τ+656298*max 0 (τ-4)+300000*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have gain:=s.boost rfl
 have f:=s.fl (by omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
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
 · rw[de5]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ
   have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a
   grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a
   grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 clear * - big ha ht mh yl yh yu pol pl
 omega
end
section
theorem cert10 {h:ℤ} {l:ℕ} (level:h=4) (jl:l≤2):
 Check ⟨464382,469570,-184626,354674,-434944,656298,300000⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 interval_cases k
 ·have c:=c10_0 row dv jl
  simp[cross,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c10_1 row dv jl
  simp[cross,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c10_2 row dv jl
  simp[cross,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c10_3 row dv jl
  simp[cross,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c10_4 row dv jl
  simp[cross,Rate.pen,Rate.node,Mix.eval]
  omega
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid cross 4150000 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end
section
theorem c11_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 853232*(a%2)≤500000*(8*a+20*ρ-8*τ)+53504*H-53504*a+482164*y+11140*τ+44432*φ+6963008+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c11_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 853232*(a%2)≤500000*(8*a+20*ρ-8*τ)+53504*H-53504*a+482164*y+11140*τ+44432*φ+3427904+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=by exact (pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega)
  have st:=b.stand (by omega)
  have tip:=b.tip (by omega)
  have pay2:=b.second jl
  unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y
  have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp par st tip pay2 weak ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ
  have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a
  have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H
  clear hard tt ao
  by_contra! no
  have hi:τ≤83:=by clear * - hn mn shortH no weak;omega
  have vals:τ=16∨τ=32∨τ=48∨τ=64∨τ=80:=by clear * - dv hi lo;omega
  rcases vals with e|e|e|e|e<;>subst τ<;>grind -ring (liaSteps:=1300)
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak
 omega
theorem c11_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 853232*(a%2)+(if 1≤a then 104492 else 0)≤500000*(8*a+20*ρ-8*τ)+53504*H-53504*a+482164*y+11140*τ+44432*φ+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega)
  have st:=b.stand (by omega)
  have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega)
  have pay2:=b.second jl
  unfold root1 at pay2
  have lo:16≤τ:=by clear * - dv hi;omega
  subst y
  have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp par st weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv
  subst ρ
  have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a
  have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H
  clear hard tt ao
  by_contra! no
  have hi:τ≤41:=by clear * - hn mn shortH no weak;omega
  have vals:τ=16∨τ=32:=by clear * - dv hi lo;omega
  rcases vals with e|e<;>subst τ<;>grind -ring (liaSteps:=1300)
 grind -ring
theorem c11_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 853232*(a%2)≤500000*(8*a+20*ρ-8*τ)+53504*H-53504*a+482164*y+11140*τ+44432*φ-3587920+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 grind -ring
theorem c11_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=2):
 853232*(a%2)≤500000*(8*a+20*ρ-8*τ)+53504*H-53504*a+482164*y+11140*τ+44432*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   have pay0:H=a→0≤φ:=by clear * - pl tt alt y0 zero dv;omega
   clear * - ha ht y0 small weak pay0 tt sz
   omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak
 omega
end
section
theorem cert11 {h:ℤ} {l:ℕ} (level:16∣h) (jl:l=2):
 Check ⟨500000,53504,-53504,482164,11140,0,44432⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 interval_cases k
 ·have c:=c11_0 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c11_1 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c11_2 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c11_3 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c11_4 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
theorem pay11 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:16∣h) (jl:l=2):
 Rate.paid tall 3988750 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert11 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end
section
theorem c12_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 853232*(a%2)≤499716*(8*a+20*ρ-8*τ)+57728*H-55456*a+481220*y+8868*τ+22706*φ+6963008+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 by_cases eq:8*a+20*ρ-8*τ= -12
 · grind -ring
 grind -ring
theorem c12_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 853232*(a%2)≤499716*(8*a+20*ρ-8*τ)+57728*H-55456*a+481220*y+8868*τ+22706*φ+3427904+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 by_cases hrd:8*a+20*ρ-8*τ= -8
 ·have hard:=hrd
  have gt:0<τ:=by exact (pos hard).1
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).2
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have par:=b.par (by omega)
  have st:=b.stand (by omega)
  have tip:=b.tip (by omega)
  have odd:=b.odd (by omega)
  have plus:=b.plus (by omega)
  unfold root1 at odd plus
  have pay3:=b.third jl
  unfold root2 root1 at pay3
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y
  have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:2≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  clear * - lo hard tt dv shortH hn mn minA pp st tip odd pay3 weak ao
  obtain ⟨v,hv⟩:4∣ρ:=by clear * - dv hard ao;omega
  subst ρ
  have ea:a=τ-10*v-1:=by clear * - hard;omega
  subst a
  have hs:H=2*t-(τ-10*v-1)-1:=by clear * - tt;omega
  subst H
  clear hard tt ao
  grind -ring
 have weak:-1≤φ:=by clear * - pl;omega
 have py:0≤y:=by clear * - hy;omega
 have low:-4≤8*a+20*ρ-8*τ:=by clear * - hrd d;omega
 have pol1:a≤H+(8*a+20*ρ-8*τ)+12:=by clear * - low mh pol;omega
 clear * - ht ha hn mn mh py low pol1 weak
 omega
theorem c12_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 853232*(a%2)+(if 1≤a then 104492 else 0)≤499716*(8*a+20*ρ-8*τ)+57728*H-55456*a+481220*y+8868*τ+22706*φ+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd
  rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by omega
  have bound:=(pos hard).1 gt
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have par:=b.par (by omega)
  have st:=b.stand (by omega)
  have deep:2≤ρ→a+5≤H:=by omega
  have tip:=b.tip (by omega)
  have odd:=b.odd (by omega)
  have plus:=b.plus (by omega)
  unfold root1 at odd plus
  have pay3:=b.third jl
  unfold root2 root1 at pay3
  have lo:32≤τ:=by clear * - dv hi;omega
  subst y
  have shortH:a+1≤t:=by clear * - bound tt;omega
  have pp:1≤a→1≤ i:=fun h=>pay h (by omega) (by omega)
  have weak:-1≤φ:=by clear * - pl;omega
  have ao:a%2=1:=by clear * - hard az;omega
  have minA:1≤a:=by clear * - ha ao;omega
  rw[hard,ao]
  rw[ite_eq_left minA]
  clear * - lo hard tt dv shortH hn mn minA pp weak ao
  obtain ⟨v,hv⟩:4∣ρ-2:=by clear * - dv hard ao;omega
  have ec:ρ=4*v+2:=by omega
  clear hv
  subst ρ
  have ea:a=τ-10*v-5:=by clear * - hard;omega
  subst a
  have hs:H=2*t-(τ-10*v-5)-1:=by clear * - tt;omega
  subst H
  clear hard tt ao
  grind -ring
 grind -ring
theorem c12_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 853232*(a%2)≤499716*(8*a+20*ρ-8*τ)+57728*H-55456*a+481220*y+8868*τ+22706*φ-3587920+150100*i+754940*m:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 grind -ring
theorem c12_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3):
 853232*(a%2)≤499716*(8*a+20*ρ-8*τ)+57728*H-55456*a+481220*y+8868*τ+22706*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:8*a+20*ρ-8*τ=0
 · have alt:a%2=0:=by clear * - az zero ht yu do0;omega
   have y0:y=0:=by clear * - az zero alt yl yh;omega
   have small:a≤H:=by clear * - zero mh pol y0;omega
   rw[zero,alt]
   by_cases low:a<10∧H=a∧τ=0
   · have af:a=0:=by clear * - low ha alt zero;omega
     clear * - af low zero y0 tt pl;omega
   clear * - ha ht y0 small dv weak low
   omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d zero;omega
 clear * - ha ht mh yl yh pol big weak
 omega
end
section
theorem cert12 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=3):
 Check ⟨499716,57728,-55456,481220,8868,0,22706⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 interval_cases k
 ·have c:=c12_0 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c12_1 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c12_2 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c12_3 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
 ·have c:=c12_4 row dw jl
  simp[tall,Rate.pen,Rate.node,Mix.eval]
  omega
theorem pay12 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=3):
 Rate.paid tall 3988750 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert12 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
