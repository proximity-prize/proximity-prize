import ProximityPrize.SubmissionBinaryLower.BetaLaw65
set_option Elab.async true
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
theorem c9b_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤446251*(8*a+20*ρ-8*τ)+694724*H-264732*a+273112*y-618797*τ+679101*max 0 (τ-4)+377640*φ+8629452:=by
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
   · clear * - rt de0 hy mh pl pol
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
   · clear * - rt de4 hy pol mh pl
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
   · clear * - rt de8 pl pol hy mh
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
   · clear * - rt de12 pl mh hy pol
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
   · clear * - rt de20 pol pl mh hy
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
   · clear * - rt de24 pl hy pol mh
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
   · clear * - rt de28 pol mh pl hy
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
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de0:8*a+20*ρ-8*τ= -12
   · clear * - rt de0 hy mh pl pol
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
   · clear * - rt de4 pl mh hy pol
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
   · clear * - rt de8 mh pl pol hy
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
   · clear * - rt de16 hy mh pl pol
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
   · clear * - rt de20 mh hy pl pol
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
   clear * - hd rt hy mh pol pl
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · clear * - rt de0 hy law ha tt pol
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
 · clear * - rt de4 hy tt pol law ha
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
 · clear * - rt de8 pol hy pl ha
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
 · clear * - rt de12 pol mh pl hy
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
 · clear * - rt de16 pl pol hy mh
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
 · clear * - rt de20 pol pl hy mh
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
 · clear * - rt de24 mh hy pol pl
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
 · clear * - rt de28 mh pol hy pl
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
 clear * - hd rt pl mh pol hy
 omega
theorem c9b_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤446251*(8*a+20*ρ-8*τ)+694724*H-264732*a+273112*y-618797*τ+679101*max 0 (τ-4)+377640*φ+4314024:=by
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
   · clear * - rt de8 first ha hy az pol pl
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
   · clear * - rt de20 hy mh pol pl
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
   · clear * - rt de28 pl mh pol hy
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
   clear * - hd rt pol pl hy mh
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 hy pl par tt pos ha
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
   · clear * - rt de8 hy az pol pl ha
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
   · clear * - rt de12 pol hy pl mh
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
   · clear * - rt de16 pl pol mh hy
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
   · clear * - rt de20 pol mh hy pl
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
   · clear * - rt de28 pl hy mh pol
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
   clear * - hd rt pol pl hy mh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de4:8*a+20*ρ-8*τ= -8
 · clear * - rt de4 hy tt pos law ha
   rw[de4]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de4;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - de4;omega
   subst a
   clear h de4
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   first | omega | grind -ring
 by_cases de8:8*a+20*ρ-8*τ= -4
 · clear * - rt de8 hy law pol tt ha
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
 · clear * - rt de12 tt pol law hy mh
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
 · clear * - rt de16 tt mh pol hy law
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
 · clear * - rt de20 pol pl hy mh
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
 · clear * - rt de24 mh pol pl hy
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
 · clear * - rt de28 mh pl hy pol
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
 clear * - hd rt mh pol pl hy
 omega
theorem c9b_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤446251*(8*a+20*ρ-8*τ)+694724*H-264732*a+273112*y-618797*τ+679101*max 0 (τ-4)+377640*φ:=by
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
   · clear * - rt de12 pl pos mh tt par hy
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
   · clear * - rt de20 hy pl pol mh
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
   · clear * - rt de24 mh pol hy pl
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
   · clear * - rt de28 hy pol pl mh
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
   clear * - hd rt pol hy mh pl
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   have sh:=s.double63 (by clear * - rt;omega)
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 hy ha pl pos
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
   · clear * - rt de16 ha pl sh hy mh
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
   · clear * - rt de20 mh pl hy sh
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
   · clear * - rt de24 sh mh hy pl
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
   · clear * - rt de28 hy mh pl sh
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
   clear * - hd rt hy pl mh sh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 have hpar (e:8*a+20*ρ-8*τ=0):= (s.hard (by clear * - jl;omega) rt (Or.inr ⟨rfl,e⟩)).par jl.1
 have sh:=s.double63 (by clear * - rt;omega)
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 pos hpar law tt ha hy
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
 · clear * - rt de16 law sh mh tt hy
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
 · clear * - rt de20 law hy sh tt mh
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
 · clear * - rt de24 tt hy law mh sh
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
 · clear * - rt de28 hy mh sh pl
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
 clear * - hd rt hy mh sh pl
 omega
theorem c9b_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤446251*(8*a+20*ρ-8*τ)+694724*H-264732*a+273112*y-618797*τ+679101*max 0 (τ-4)+377640*φ-4291900:=by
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
   clear * - hd rt hy pl mh eq
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 hy tri mh pl eq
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
   clear * - hd rt eq mh hy pl
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 eq hy mh tt law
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
 clear * - hd rt eq hy pl mh
 omega
theorem c9b_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1≤l∧l≤2):
 526312*(a%2)≤446251*(8*a+20*ρ-8*τ)+694724*H-264732*a+273112*y-618797*τ+679101*max 0 (τ-4)+377640*φ:=by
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
   · clear * - rt de12 pl e0 par tt yl mh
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
   · clear * - rt de16 pol yl yh pl mh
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
   · clear * - rt de20 yl pl pol mh yh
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
   · clear * - rt de24 pl yh mh yl pol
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
   · clear * - rt de28 yh yl pl pol mh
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
   clear * - hd rt pol pl yh yl mh
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 tt boost ha yu pl pos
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
   · clear * - rt de16 yu pol az pl ha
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
   · clear * - rt de20 az mh pol pl yu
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
   · clear * - rt de24 pol pl yu mh
     rw[de24]
     obtain ⟨u,h⟩:2∣ρ-1:=by clear * - de24;omega
     have e:ρ=2*u+1:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(-1):=by clear * - de24;omega
     subst a
     clear h de24
     subst τ
     first | omega | grind -ring
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 mh pol yu pl
     rw[de28]
     obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de28;omega
     have e:ρ=2*u+0:=by clear * - h;omega
     subst ρ
     have e:a=τ-5*u+(2):=by clear * - de28;omega
     subst a
     clear h de28
     subst τ
     first | omega | grind -ring
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28;omega
   clear * - hd rt pl pol mh yu
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by exact ⟨yl,yh⟩
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 have law:=bound.2 jl
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 yl dv law tt ha pos pl yu mh az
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
 · clear * - rt de16 law mh tt dv pol yu ha pl az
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
 · clear * - rt de20 tt law mh pol yu ha dv pl az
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
 · clear * - rt de24 az pl pol tt yu mh ha dv law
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
 · clear * - rt de28 pol pl mh yu ha dv tt law az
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
 clear * - hd rt mh pl pol yu
 omega
theorem cert9b {h:ℤ} {l:ℕ} (level:h=4) (jl:1≤l∧l≤2):
 Check ⟨446251,694724,-264732,273112,-618797,679101,377640⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c9b_0 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9b_1 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9b_2 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9b_3 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9b_4 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:A+4*R≤W-4):
 Rate.paid cross 4188805 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9b level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
