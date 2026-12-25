import ProximityPrize.SubmissionBinaryLower.BetaLaw65
set_option Elab.async true
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
theorem c9a_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456641*(8*a+20*ρ-8*τ)+652443*H-305571*a+315053*y-535674*τ+317848*max 0 (τ-4)+377605*φ+8629452:=by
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
   · clear * - rt de0 pl pol mh hy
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
   · clear * - rt de4 pl mh pol hy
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
   · clear * - rt de8 pol pl hy mh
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
   · clear * - rt de12 mh pol pl hy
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
   · clear * - rt de16 pl pol hy mh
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
   · clear * - rt de24 pol hy mh pl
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
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de0 de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt pl pol hy mh
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de0:8*a+20*ρ-8*τ= -12
   · clear * - rt de0 pol mh hy pl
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
   · clear * - rt de4 pl ha pol hy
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
   · clear * - rt de8 pol mh pl hy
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
   · clear * - rt de12 hy pl mh pol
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
   · clear * - rt de16 hy pol pl mh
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
   · clear * - rt de24 mh hy pl pol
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
   have hd:20≤8*a+20*ρ-8*τ:=by clear * - de de0 de4 de8 de12 de16 de20 de24 de28;omega
   clear * - hd rt pol hy pl mh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · clear * - rt de0 law pol mh hy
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
 · clear * - rt de4 hy law mh pol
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
 · clear * - rt de8 hy ha law pol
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
 · clear * - rt de16 pol law hy mh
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
 · clear * - rt de20 pol mh hy law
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
 · clear * - rt de24 pol hy mh law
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
 · clear * - rt de28 pol law mh hy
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
 clear * - hd rt hy pol law mh
 omega
theorem c9a_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456641*(8*a+20*ρ-8*τ)+652443*H-305571*a+315053*y-535674*τ+317848*max 0 (τ-4)+377605*φ+4314024:=by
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
   · clear * - rt de8 pol first hy fa mh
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
   · clear * - rt de12 hy mh fa pol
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
   · clear * - rt de16 mh pl pol hy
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
   · clear * - rt de20 mh pol pl hy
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
   · clear * - rt de24 pol pl hy mh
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
   clear * - hd rt mh pol pl hy
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de4:8*a+20*ρ-8*τ= -8
   · clear * - rt de4 pos ha fa hy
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
   · clear * - rt de8 hy first fa pol ha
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
   · clear * - rt de16 hy mh pol pl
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
   · clear * - rt de20 pl pol mh hy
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
   · clear * - rt de24 hy mh pl pol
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
   · clear * - rt de28 pol hy pl mh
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
   clear * - hd rt pl pol hy mh
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de4:8*a+20*ρ-8*τ= -8
 · clear * - rt de4 law pos hy ha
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
 · clear * - rt de8 law hy ha pol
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
 · clear * - rt de12 law mh pol hy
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
 · clear * - rt de16 law hy pol mh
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
 · clear * - rt de24 law pol mh hy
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
 · clear * - rt de28 pol law hy mh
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
 clear * - hd rt hy law pol mh
 omega
theorem c9a_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456641*(8*a+20*ρ-8*τ)+652443*H-305571*a+315053*y-535674*τ+317848*max 0 (τ-4)+377605*φ:=by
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
   · clear * - rt de12 pos hy mh fa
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
   · clear * - rt de20 hy mh pl pol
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
   · clear * - rt de24 hy mh pl pol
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
   · clear * - rt de28 pl hy pol mh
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
   clear * - hd rt mh pol hy pl
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   have sh:=s.double63 (by clear * - rt;omega)
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 ha pos hy pl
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
   · clear * - rt de16 mh sh hy pl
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
   · clear * - rt de28 mh pl hy sh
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
   clear * - hd rt hy mh sh pl
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by clear * - hy;omega
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 have hardA (e:8*a+20*ρ-8*τ=0):= (s.hard (by clear * - jl;omega) rt (Or.inr ⟨rfl,e⟩)).A jl
 have sh:=s.double63 (by clear * - rt;omega)
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 law tt law2 hy pos ha
   rw[de12]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - de12;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - de12;omega
   subst a
   clear h de12
   rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
   first | omega | grind -ring
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 mh hy sh law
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
 · clear * - rt de20 hy law sh mh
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
 · clear * - rt de24 mh hy law sh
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
 · clear * - rt de28 sh law mh hy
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
 clear * - hd rt hy sh mh law
 omega
theorem c9a_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456641*(8*a+20*ρ-8*τ)+652443*H-305571*a+315053*y-535674*τ+317848*max 0 (τ-4)+377605*φ-4291900:=by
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
   clear * - hd rt eq hy pl mh
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de28:8*a+20*ρ-8*τ= 16
   · clear * - rt de28 eq tri pl hy mh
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
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 hy mh law eq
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
 clear * - hd rt eq hy mh law
 omega
theorem c9a_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 526312*(a%2)≤456641*(8*a+20*ρ-8*τ)+652443*H-305571*a+315053*y-535674*τ+317848*max 0 (τ-4)+377605*φ:=by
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
   · clear * - rt de12 mh fa e0 tt yl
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
   · clear * - rt de16 yl pol mh fa yh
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
   · clear * - rt de20 mh yh pol yl fa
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
   · clear * - rt de24 pl pol yh mh yl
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
   · clear * - rt de28 mh pol yh pl yl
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
   clear * - hd rt mh yl pl yh pol
   omega
 by_cases rt4:τ=4
 · have rt:=rt4
   by_cases de12:8*a+20*ρ-8*τ= 0
   · clear * - rt de12 pl pos yu ha tt boost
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
   · clear * - rt de16 tt mh pl tr1 pol yu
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
   · clear * - rt de20 mh pol pl yu tt outside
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
   · clear * - rt de24 yu pl mh pol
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
   · clear * - rt de28 pol yu mh fa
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
   clear * - hd rt yu mh pol pl
   omega
 have rt:8≤τ:=by clear * - ht dv rt0 rt4;omega
 have yt:0≤y∧y≤1:=by exact ⟨yl,yh⟩
 have bound:=lawMid65 (s.law64 (by clear * - jl;omega) rt) (by clear * - de;omega) rt ha yt.1 yt.2 (by clear * - tt ha mh yt;omega) pl
 obtain ⟨law,law2⟩:=bound.1 jl
 by_cases de12:8*a+20*ρ-8*τ= 0
 · clear * - rt de12 law2 law yl dv ha tt pos pl yu mh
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
   · first | omega | grind -ring
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;first | omega | grind -ring
   subst τ;first | omega | grind -ring
 by_cases de16:8*a+20*ρ-8*τ= 4
 · clear * - rt de16 law tt yu dv pol mh ha pl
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
   · by_cases hu:u≤2
     · have hu':u=2∨u≤1:=by omega
       rcases hu' with e|e
       · subst u;omega
       omega
     have ap:(τ-5*u+(-2))%2≤H:=by clear * - tt mh;omega
     by_cases ha4:τ-5*u+(-2)≤4
     · omega
     omega
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;first | omega | grind -ring
   subst τ;first | omega | grind -ring
 by_cases de20:8*a+20*ρ-8*τ= 8
 · clear * - rt de20 tt law2 yu pol mh pl ha dv law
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
   · first | omega | grind -ring
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;first | omega | grind -ring
   subst τ;first | omega | grind -ring
 by_cases de24:8*a+20*ρ-8*τ= 12
 · clear * - rt de24 law2 yu tt pl mh pol ha dv law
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
   · first | omega | grind -ring
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;first | omega | grind -ring
   subst τ;first | omega | grind -ring
 by_cases de28:8*a+20*ρ-8*τ= 16
 · clear * - rt de28 tt mh law law2 yu pol ha dv pl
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
   · first | omega | grind -ring
   have vals:τ=8∨τ=12:=by clear * - rt dv hh;omega
   rcases vals with h8|h12
   · subst τ;first | omega | grind -ring
   subst τ;first | omega | grind -ring
 have sy:=yu (by clear * - rt;omega)
 subst y
 have ap:a%2≤H:=by clear * - tt mh;omega
 rw[max_eq_right (by clear * - rt;omega : (0:ℤ)≤τ-4)]
 by_cases big20:8*a+20*ρ-8*τ=20
 · clear * - rt big20 law law2 tt pol mh ha pl ap dv
   rw[big20]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big20;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - big20;omega
   subst a
   clear h big20
   by_cases hu:u≤ -3 <;> omega
 by_cases big24:8*a+20*ρ-8*τ=24
 · clear * - rt big24 law law2 tt pol mh ha pl ap dv
   rw[big24]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big24;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(3):=by clear * - big24;omega
   subst a
   clear h big24
   omega
 by_cases big28:8*a+20*ρ-8*τ=28
 · clear * - rt big28 law law2 tt pol mh ha pl ap dv
   rw[big28]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big28;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - big28;omega
   subst a
   clear h big28
   omega
 by_cases big32:8*a+20*ρ-8*τ=32
 · clear * - rt big32 law law2 tt pol mh ha pl ap dv
   rw[big32]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big32;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(4):=by clear * - big32;omega
   subst a
   clear h big32
   omega
 by_cases big36:8*a+20*ρ-8*τ=36
 · clear * - rt big36 law law2 tt pol mh ha pl ap dv
   rw[big36]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big36;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - big36;omega
   subst a
   clear h big36
   omega
 by_cases big40:8*a+20*ρ-8*τ=40
 · clear * - rt big40 law law2 tt pol mh ha pl ap dv
   rw[big40]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big40;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(5):=by clear * - big40;omega
   subst a
   clear h big40
   omega
 by_cases big44:8*a+20*ρ-8*τ=44
 · clear * - rt big44 law law2 tt pol mh ha pl ap dv
   rw[big44]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big44;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(3):=by clear * - big44;omega
   subst a
   clear h big44
   omega
 by_cases big48:8*a+20*ρ-8*τ=48
 · clear * - rt big48 law law2 tt pol mh ha pl ap dv
   rw[big48]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big48;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(6):=by clear * - big48;omega
   subst a
   clear h big48
   omega
 by_cases big52:8*a+20*ρ-8*τ=52
 · clear * - rt big52 law law2 tt pol mh ha pl ap dv
   rw[big52]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big52;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(4):=by clear * - big52;omega
   subst a
   clear h big52
   omega
 by_cases big56:8*a+20*ρ-8*τ=56
 · clear * - rt big56 law law2 tt pol mh ha pl ap dv
   rw[big56]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big56;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(7):=by clear * - big56;omega
   subst a
   clear h big56
   omega
 by_cases big60:8*a+20*ρ-8*τ=60
 · clear * - rt big60 law law2 tt pol mh ha pl ap dv
   rw[big60]
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - big60;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(5):=by clear * - big60;omega
   subst a
   clear h big60
   omega
 by_cases big64:8*a+20*ρ-8*τ=64
 · clear * - rt big64 law law2 tt pol mh ha pl ap dv
   rw[big64]
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - big64;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(8):=by clear * - big64;omega
   subst a
   clear h big64
   omega
 have hd:68≤8*a+20*ρ-8*τ:=by clear * - de de12 de16 de20 de24 de28 big20 big24 big28 big32 big36 big40 big44 big48 big52 big56 big60 big64;omega
 clear * - hd rt mh pl pol law ha ap
 omega
theorem cert9a {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check ⟨456641,652443,-305571,315053,-535674,317848,377605⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=c9a_0 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9a_1 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9a_2 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9a_3 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=c9a_4 row dw jl;simp[cross,Rate.pen,Rate.node,Mix.eval];omega
theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R≤W-4):
 Rate.paid cross 4188805 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9a level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
