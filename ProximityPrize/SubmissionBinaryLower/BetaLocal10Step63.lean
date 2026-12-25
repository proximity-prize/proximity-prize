import ProximityPrize.SubmissionBinaryLower.BetaLaw65
set_option Elab.async true
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
theorem c10_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456643*(8*a+20*ρ-8*τ)+573628*H-226772*a+393892*y-535664*τ+518836*max 0 (τ-4)+377620*φ+8629452:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have fa:=f.a jl
 have hy:=s.node (by decide)
 obtain ⟨de,pol⟩:=s.z rfl
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de0:8*a+20*ρ-8*τ= -12
   · clear * - rt de0 pol pl hy mh
     rw[de0]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de0;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-4):=by clear * - de0;omega
     subst a
     clear h de0
     subst τ
     omega
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 pol pl mh hy
     rw[de4]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de4;omega
     subst a
     clear h de4
     subst τ
     omega
   by_cases de8:8*a+20*ρ-8*τ= -4
   · clear * - rt de8 hy pl mh pol
     rw[de8]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-3):=by clear * - de8;omega
     subst a
     clear h de8
     subst τ
     omega
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 hy pl pol mh
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 pl hy pol mh
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     omega
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 mh pl hy pol
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 pl hy mh pol
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 mh pol pl hy
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de0 de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt mh pl pol hy
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de0:8*a+20*ρ-8*τ= -12
   · clear * - rt de0 pol fa hy ha
     rw[de0]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de0;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-4):=by clear * - de0;omega
     subst a
     clear h de0
     subst τ
     first | omega | grind -ring
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 pl hy ha pol
     rw[de4]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de4;omega
     subst a
     clear h de4
     subst τ
     omega
   by_cases de8:8*a+20*ρ-8*τ= -4
   · clear * - rt de8 pol hy mh pl
     rw[de8]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-3):=by clear * - de8;omega
     subst a
     clear h de8
     subst τ
     omega
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 mh pl hy pol
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 pl mh pol hy
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     omega
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 pl hy pol mh
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 mh pl pol hy
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 pol mh hy pl
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de0 de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt pl mh pol hy
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · clear * - rt de0 law hy pol ha
   rw[de0]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de0;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-4):=by clear * - de0;omega
   subst a
   clear h de0
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de4:8*a+20*ρ-8*τ= -8
 · clear * - rt de4 law mh hy pol
   rw[de4]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de4;omega
   subst a
   clear h de4
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de8:8*a+20*ρ-8*τ= -4
 · clear * - rt de8 law hy mh pol
   rw[de8]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-3):=by clear * - de8;omega
   subst a
   clear h de8
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 hy mh law pol
   rw[de12]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - de12;omega
   subst a
   clear h de12
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 hy law pol mh
   rw[de16]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-2):=by clear * - de16;omega
   subst a
   clear h de16
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de20:8*a+20*ρ-8*τ= 8
 · clear * - rt de20 mh pol law hy
   rw[de20]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - de20;omega
   subst a
   clear h de20
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de24:8*a+20*ρ-8*τ= 12
 · clear * - rt de24 pol mh hy law
   rw[de24]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de24;omega
   subst a
   clear h de24
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 hy pol mh law
   rw[de28]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - de28;omega
   subst a
   clear h de28
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de0 de4 de8 de12 de16 de20 de24 de28;omega
 clear * - hd rt law mh pol hy
 omega
theorem c10_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456643*(8*a+20*ρ-8*τ)+573628*H-226772*a+393892*y-535664*τ+518836*max 0 (τ-4)+377620*φ+4314024:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have fa:=f.a jl
 have hy:=s.node (by decide)
 obtain ⟨de,pol,pos,first,tr⟩:=s.o rfl
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 pos
     rw[de4]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de4;omega
     subst a
     clear h de4
     subst τ
     omega
   by_cases de8:8*a+20*ρ-8*τ= -4
   · clear * - rt de8 pol first mh hy pl
     rw[de8]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-3):=by clear * - de8;omega
     subst a
     clear h de8
     subst τ
     omega
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 pl hy pol mh
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 pol pl hy mh
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     omega
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 mh pl pol hy
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 pl pol hy mh
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 hy mh pl pol
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt hy mh pl pol
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 ha fa pos hy
     rw[de4]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de4;omega
     subst a
     clear h de4
     subst τ
     first | omega | grind -ring
   by_cases de8:8*a+20*ρ-8*τ= -4
   · clear * - rt de8 ha hy pol first pl
     rw[de8]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-3):=by clear * - de8;omega
     subst a
     clear h de8
     subst τ
     omega
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 pl pol hy mh
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 mh pol hy pl
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     omega
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 pl hy pol mh
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 pl mh pol hy
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 hy pl pol mh
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt pol hy pl mh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de4:8*a+20*ρ-8*τ= -8
 · clear * - rt de4 hy law ha pos
   rw[de4]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de4;omega
   subst a
   clear h de4
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de8:8*a+20*ρ-8*τ= -4
 · clear * - rt de8 hy law mh pol
   rw[de8]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de8;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-3):=by clear * - de8;omega
   subst a
   clear h de8
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 pol mh hy law
   rw[de12]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - de12;omega
   subst a
   clear h de12
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 mh pol hy law
   rw[de16]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-2):=by clear * - de16;omega
   subst a
   clear h de16
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de20:8*a+20*ρ-8*τ= 8
 · clear * - rt de20 mh law pol hy
   rw[de20]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - de20;omega
   subst a
   clear h de20
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de24:8*a+20*ρ-8*τ= 12
 · clear * - rt de24 mh law pol hy
   rw[de24]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de24;omega
   subst a
   clear h de24
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 hy mh pol law
   rw[de28]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - de28;omega
   subst a
   clear h de28
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de4 de8 de12 de16 de20 de24 de28;omega
 clear * - hd rt mh hy pol law
 omega
theorem c10_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456643*(8*a+20*ρ-8*τ)+573628*H-226772*a+393892*y-535664*τ+518836*max 0 (τ-4)+377620*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have fa:=f.a jl
 have hy:=s.node (by decide)
 obtain ⟨de,pol,ps,mi,tr,no4⟩:=s.d rfl
 have pos:=And.intro ps no4
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 hy fa mh pos
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 pl hy mh pol
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     omega
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 hy pol mh pl
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 pol pl mh hy
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 pl pol hy mh
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
   clear * - hd rt hy pol mh pl
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   have sh:=s.double63 (by clear * - rt;omega)
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 pos ha pl hy
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 sh ha mh pl hy
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     first | omega | grind -ring
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 sh hy mh pl
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 hy mh sh pl
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 pl hy mh sh
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
   clear * - hd rt mh hy pl sh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 have hardA (e:8*a+20*ρ-8*τ=0):= (s.hard (by clear * - jl;omega) rt (Or.inr ⟨rfl,e⟩)).A jl
 have sh:=s.double63 (by clear * - rt;omega)
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 ha pos law hy
   rw[de12]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - de12;omega
   subst a
   clear h de12
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 hy mh sh law
   rw[de16]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-2):=by clear * - de16;omega
   subst a
   clear h de16
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de20:8*a+20*ρ-8*τ= 8
 · clear * - rt de20 law hy mh sh
   rw[de20]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - de20;omega
   subst a
   clear h de20
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de24:8*a+20*ρ-8*τ= 12
 · clear * - rt de24 mh law pol hy
   rw[de24]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de24;omega
   subst a
   clear h de24
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 hy law mh sh
   rw[de28]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - de28;omega
   subst a
   clear h de28
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
 clear * - hd rt mh hy law sh
 omega
theorem c10_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456643*(8*a+20*ρ-8*τ)+573628*H-226772*a+393892*y-535664*τ+518836*max 0 (τ-4)+377620*φ-4291900:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have fa:=f.a jl
 have hy:=s.node (by decide)
 obtain ⟨de,eq,tri⟩:=s.tri rfl
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 eq
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de28;omega
   clear * - hd rt hy pl eq mh
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 mh eq pl hy
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de28;omega
   clear * - hd rt mh hy pl eq
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 law mh eq hy
   rw[de28]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - de28;omega
   subst a
   clear h de28
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   omega
 have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de28;omega
 clear * - hd rt law hy eq mh
 omega
theorem c10_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456643*(8*a+20*ρ-8*τ)+573628*H-226772*a+393892*y-535664*τ+518836*max 0 (τ-4)+377620*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have fa:=f.a jl
 obtain ⟨⟨yl,yh⟩,yu,de,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have e0:=(s.extra rfl).2.2.1
 have boost:=s.boost rfl
 have boost:τ=4→a=4→ρ=0→H=4→2≤φ:=fun a1 a2 a3 a4=>boost a1 a2 a3 a4 (by clear * - jl;omega)
 have outside:=s.outsideFour64 rfl jl
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 fa yl e0 mh
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 mh pl yh pol yl
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     first | omega | grind -ring
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 yl pol mh pl yh
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     omega
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 pl yl yh pol mh
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 pl yl pol mh yh
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
   clear * - hd rt pl yh pol mh yl
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 ha boost pl tt pos yu
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     omega
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 mh yu tr1 fa tt pol
     rw[de16]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-2):=by clear * - de16;omega
     subst a
     clear h de16
     subst τ
     first | omega | grind -ring
   by_cases de20:8*a+20*ρ-8*τ= 8
   · clear * - rt de20 tt yu pl pol mh
     rw[de20]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(1):=by clear * - de20;omega
     subst a
     clear h de20
     subst τ
     first | omega | grind -ring
   by_cases de24:8*a+20*ρ-8*τ= 12
   · clear * - rt de24 mh yu pl pol
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     omega
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 yl pol pl yh mh
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     omega
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
   clear * - hd rt yh yl mh pl pol
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by exact ⟨yl,yh⟩
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 law mh pos yl ha dv pl yu tt
   rw[de12]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - de12;omega
   subst a
   clear h de12
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   have sy:=yu (by clear * - rt;omega)
   subst y
   by_cases hh:16≤τ
   · omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;omega
   subst τ;omega
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 yu pol tt pl mh law2 ha dv law
   rw[de16]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de16;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-2):=by clear * - de16;omega
   subst a
   clear h de16
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   have sy:=yu (by clear * - rt;omega)
   subst y
   by_cases hh:16≤τ
   · omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;omega
   subst τ;omega
 by_cases de20:8*a+20*ρ-8*τ= 8
 · clear * - rt de20 yu mh pol law ha dv pl tt
   rw[de20]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de20;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - de20;omega
   subst a
   clear h de20
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   have sy:=yu (by clear * - rt;omega)
   subst y
   by_cases hh:16≤τ
   · omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;omega
   subst τ;omega
 by_cases de24:8*a+20*ρ-8*τ= 12
 · clear * - rt de24 law mh yu pol ha dv pl tt
   rw[de24]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de24;omega
   subst a
   clear h de24
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   have sy:=yu (by clear * - rt;omega)
   subst y
   by_cases hh:16≤τ
   · omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;omega
   subst τ;omega
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 yl pol yh mh law ha dv pl yu tt
   rw[de28]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - de28;omega
   subst a
   clear h de28
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   have sy:=yu (by clear * - rt;omega)
   subst y
   by_cases hh:16≤τ
   · omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;omega
   subst τ;omega
 have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
 clear * - hd rt law pol yl yh mh
 omega
theorem cert10 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check ⟨456643,573628,-226772,393892,-535664,518836,377620⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c10_0 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_1 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_2 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_3 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10_4 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid cross 4188805 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
