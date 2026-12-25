import ProximityPrize.SubmissionBinaryLower.BetaLaw65
set_option Elab.async true
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
theorem c10b_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤453561*(8*a+20*ρ-8*τ)+598292*H-226780*a+369263*y-560320*τ+617352*max 0 (τ-4)+377637*φ+8629452:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have az:=f.az jl.1
 have par:t%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have hs:=f.s;have hr:=f.r;omega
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
   · clear * - rt de4 hy pl pol mh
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
   · clear * - rt de12 hy pol mh pl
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
   · clear * - rt de16 pol mh hy pl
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
   · clear * - rt de20 pl pol hy mh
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
   · clear * - rt de24 mh pol pl hy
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
   · clear * - rt de28 hy pol mh pl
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
   clear * - hd rt mh hy pl pol
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de0:8*a+20*ρ-8*τ= -12
   · clear * - rt de0 pol hy ha pl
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
   · clear * - rt de4 pol pl ha hy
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
   · clear * - rt de8 ha hy pl pol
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
   · clear * - rt de12 pol pl hy mh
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
   · clear * - rt de20 mh hy pol pl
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
   · clear * - rt de28 pl mh hy pol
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
   clear * - hd rt pol mh pl hy
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · clear * - rt de0 law pol tt hy ha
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
 · clear * - rt de4 pol law hy tt ha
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
 · clear * - rt de8 pl mh hy pol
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
 · clear * - rt de12 pl pol hy mh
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
 · clear * - rt de16 mh pol hy pl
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
 · clear * - rt de20 pol hy mh pl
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
 · clear * - rt de24 hy mh pol pl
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
 · clear * - rt de28 hy mh pol pl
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
 clear * - hd rt mh pl pol hy
 omega
theorem c10b_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤453561*(8*a+20*ρ-8*τ)+598292*H-226780*a+369263*y-560320*τ+617352*max 0 (τ-4)+377637*φ+4314024:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have az:=f.az jl.1
 have par:t%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have hs:=f.s;have hr:=f.r;omega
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
   · clear * - rt de8 pol hy pl mh first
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
   · clear * - rt de12 pol pl hy mh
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
   · clear * - rt de16 mh hy pl pol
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
   · clear * - rt de20 pol hy pl mh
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
   · clear * - rt de24 pl mh hy pol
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
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt hy mh pl pol
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 hy ha tt par pl pos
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
   · clear * - rt de8 hy pl pol az ha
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
   · clear * - rt de12 mh hy pol pl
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
   · clear * - rt de24 pl mh hy pol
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
   · clear * - rt de28 pol pl mh hy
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
   clear * - hd rt mh pl hy pol
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de4:8*a+20*ρ-8*τ= -8
 · clear * - rt de4 tt ha hy pos law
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
 · clear * - rt de8 hy law ha pol tt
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
 · clear * - rt de12 pol law tt hy mh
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
 · clear * - rt de16 pol hy mh pl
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
 · clear * - rt de20 hy pol mh pl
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
 · clear * - rt de24 hy pl pol mh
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
 · clear * - rt de28 pl mh pol hy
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
 clear * - hd rt pl hy pol mh
 omega
theorem c10b_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤453561*(8*a+20*ρ-8*τ)+598292*H-226780*a+369263*y-560320*τ+617352*max 0 (τ-4)+377637*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have az:=f.az jl.1
 have par:t%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have hs:=f.s;have hr:=f.r;omega
 have hy:=s.node (by decide)
 obtain ⟨de,pol,ps,mi,tr,no4⟩:=s.d rfl
 have pos:=And.intro ps no4
 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 hy pos par pl mh tt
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
   · clear * - rt de16 hy pol mh pl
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
   · clear * - rt de28 hy pl mh pol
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
   · clear * - rt de12 pl ha hy pos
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
   · clear * - rt de16 pl mh ha hy sh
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
   · clear * - rt de20 hy mh pl sh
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
   · clear * - rt de28 hy sh mh pl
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
   clear * - hd rt sh mh pl hy
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 have hpar (e:8*a+20*ρ-8*τ=0):= (s.hard (by clear * - jl;omega) rt (Or.inr ⟨rfl,e⟩)).par jl.1
 have sh:=s.double63 (by clear * - rt;omega)
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 tt ha hy pos hpar pl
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
 · clear * - rt de16 hy sh law tt mh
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
 · clear * - rt de20 law mh tt hy sh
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
 · clear * - rt de24 mh sh hy pl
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
 · clear * - rt de28 hy pl sh mh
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
 clear * - hd rt sh pl hy mh
 omega
theorem c10b_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤453561*(8*a+20*ρ-8*τ)+598292*H-226780*a+369263*y-560320*τ+617352*max 0 (τ-4)+377637*φ-4291900:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have az:=f.az jl.1
 have par:t%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have hs:=f.s;have hr:=f.r;omega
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
   clear * - hd rt hy mh pl eq
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 mh pl eq tri hy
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
   clear * - hd rt pl mh eq hy
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 mh pl eq hy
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
 clear * - hd rt pl eq hy mh
 omega
theorem c10b_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤453561*(8*a+20*ρ-8*τ)+598292*H-226780*a+369263*y-560320*τ+617352*max 0 (τ-4)+377637*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have az:=f.az jl.1
 have par:t%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have hs:=f.s;have hr:=f.r;omega
 obtain ⟨⟨yl,yh⟩,yu,de,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have e0:=(s.extra rfl).2.2.1
 have boost:=s.boost rfl
 have boost:τ=4→a=4→ρ=0→H=4→2≤φ:=fun a1 a2 a3 a4=>boost a1 a2 a3 a4 (by clear * - jl;omega)

 by_cases rt0:τ=0
 · have rt:=rt0
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 yl e0 pl par tt mh
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     first | omega | grind -ring
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 yl pol yh mh pl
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
   · clear * - rt de20 mh pl pol yh yl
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
   · clear * - rt de24 mh pol yl yh pl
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
   · clear * - rt de28 pol yh yl pl mh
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
   clear * - hd rt mh yl yh pol pl
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 ha tt yu boost pl pol
     rw[de12]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(0):=by clear * - de12;omega
     subst a
     clear h de12
     subst τ
     first | omega | grind -ring
   by_cases de16:8*a+20*ρ-8*τ= 4
   · clear * - rt de16 yu ha pol pl az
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
   · clear * - rt de20 mh yu pol az pl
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
   · clear * - rt de24 pol mh pl yu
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
   · clear * - rt de28 yl pol yh pl mh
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
   clear * - hd rt yl yh pol pl mh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by exact ⟨yl,yh⟩
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 dv law ha tt pos yu pl mh az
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
 · clear * - rt de16 pol yu law tt mh ha dv pl az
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
 · clear * - rt de20 yu law tt pol mh ha dv pl az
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
 · clear * - rt de24 mh pl pol yu ha dv tt law az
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
 · clear * - rt de28 mh yl pl yh pol ha dv yu tt law az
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
 clear * - hd rt pol pl mh yh yl
 omega
theorem cert10b {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2):
 Check ⟨453561,598292,-226780,369263,-560320,617352,377637⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c10b_0 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10b_1 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10b_2 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10b_3 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c10b_4 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay10b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid cross 4188805 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10b level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
