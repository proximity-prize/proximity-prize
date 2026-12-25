import ProximityPrize.SubmissionBinaryLower.BetaMini65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
private theorem costOne0 {j:ℕ} (hj:True) {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t 0 i m) (dv:1∣τ)
 (v:Mini65 j 0 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 0 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-1)) φ+r.node 0+(r.i*i+r.m*m)) ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.low (by decide)
 obtain ⟨de,pol⟩:=s.z rfl
 clear s v
 grind -ring (liaSteps:=4000)
private theorem costOne1 {j:ℕ} (hj:True) {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t 0 i m) (dv:1∣τ)
 (v:Mini65 j 1 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 1 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-1)) φ+r.node 1+(r.i*i+r.m*m)) ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.low (by decide)
 obtain ⟨de,pol,pos,first,tr⟩:=s.o rfl
 have oi:=s.one rfl
 clear s v
 by_cases d8m:8*a+20*ρ-8*τ=-8
 · by_cases nt:τ=0
   ·clear * - nt d8m pos
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8m pos hy ha
   omega
 have de: -4≤8*a+20*ρ-8*τ:=by clear * - de d8m;omega
 clear d8m
 by_cases d4m:8*a+20*ρ-8*τ=-4
 · by_cases nt:τ=0
   ·clear * - nt d4m pol mh first hy
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4m ha hy mh pol
   omega
 have de: 0≤8*a+20*ρ-8*τ:=by clear * - de d4m;omega
 clear d4m
 by_cases d0p:8*a+20*ρ-8*τ=0
 · by_cases nt:τ=0
   ·clear * - nt d0p pol mh hy
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d0p mh pol hy
   omega
 have de: 4≤8*a+20*ρ-8*τ:=by clear * - de d0p;omega
 clear d0p
 by_cases d4p:8*a+20*ρ-8*τ=4
 · by_cases nt:τ=0
   ·clear * - nt d4p hy pol mh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4p mh pol hy
   omega
 have big:8≤8*a+20*ρ-8*τ:=by omega
 clear * - ha ht mh pol big hy
 grind -ring (liaSteps:=1000)
private theorem costOne2 {j:ℕ} (hj:True) {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t 0 i m) (dv:1∣τ)
 (v:Mini65 j 2 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 2 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-1)) φ+r.node 2+(r.i*i+r.m*m)) ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.mid (by decide)
 obtain ⟨de,pol,pos,mi,tr,no4⟩:=s.d rfl
 have ti:=s.two rfl
 have sh:=s.double63
 clear s v
 grind -ring (liaSteps:=4000)
private theorem costOne3 {j:ℕ} (hj:True) {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t 0 i m) (dv:1∣τ)
 (v:Mini65 j 3 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 3 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-1)) φ+r.node 3+(r.i*i+r.m*m)) ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.mid (by decide)
 obtain ⟨de,simple,tr⟩:=s.tri rfl
 clear s v
 grind -ring (liaSteps:=4000)
private theorem costOne4 {j:ℕ} (hj:True) {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t 0 i m) (dv:1∣τ)
 (v:Mini65 j 4 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 4 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-1)) φ+r.node 4+(r.i*i+r.m*m)) ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,de,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,_,_,_⟩:=s.extra rfl
 clear s v
 by_cases d0p:8*a+20*ρ-8*τ=0
 · by_cases nt:τ=0
   ·clear * - nt d0p e0 yh tt mh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d0p ha pos yu mh
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d0p;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - d0p;omega
   subst a
   clear h d0p
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: 4≤8*a+20*ρ-8*τ:=by clear * - de d0p;omega
 clear d0p
 by_cases d4p:8*a+20*ρ-8*τ=4
 · by_cases nt:τ=0
   ·clear * - nt d4p pol mh yh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4p e1 yu mi tt mh pol
   omega
 have de: 8≤8*a+20*ρ-8*τ:=by clear * - de d4p;omega
 clear d4p
 by_cases d8p:8*a+20*ρ-8*τ=8
 · by_cases nt:τ=0
   ·clear * - nt d8p mh yh pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8p yu pol tt e2 mh ha
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d8p;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(1):=by clear * - d8p;omega
   subst a
   clear h d8p
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: 12≤8*a+20*ρ-8*τ:=by clear * - de d8p;omega
 clear d8p
 by_cases d12p:8*a+20*ρ-8*τ=12
 · by_cases nt:τ=0
   ·clear * - nt d12p mh yh pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d12p pol yu mh
   omega
 have de: 16≤8*a+20*ρ-8*τ:=by clear * - de d12p;omega
 clear d12p
 by_cases d16p:8*a+20*ρ-8*τ=16
 · by_cases nt:τ=0
   ·clear * - nt d16p mh yh pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d16p mh pol yu
   omega
 have de: 20≤8*a+20*ρ-8*τ:=by clear * - de d16p;omega
 clear d16p
 by_cases d20p:8*a+20*ρ-8*τ=20
 · by_cases nt:τ=0
   ·clear * - nt d20p mh pol yh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d20p pol yu mh
   omega
 have big:24≤8*a+20*ρ-8*τ:=by clear * - de d20p;omega
 clear * - big mh pol yl yh
 omega
theorem smallOne65 {j:ℕ} (hj:True):Check65 ⟨2987654,12592595,-1493827,-26170,-16073728,20092160,0⟩ ⟨75507705,37747710,37554125,4605230,0,0,0⟩ 1 j:=by
 intro k a H ρ τ y t φ i m s dv v
 have lim:=s.kind
 interval_cases k
 ·exact costOne0 (j:=j) hj s dv v
 ·exact costOne1 (j:=j) hj s dv v
 ·exact costOne2 (j:=j) hj s dv v
 ·exact costOne3 (j:=j) hj s dv v
 ·exact costOne4 (j:=j) hj s dv v
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
