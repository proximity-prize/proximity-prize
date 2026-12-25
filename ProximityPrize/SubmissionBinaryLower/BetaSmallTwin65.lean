import ProximityPrize.SubmissionBinaryLower.BetaMini65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
private theorem costTwin0 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 0 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 0 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 0+(r.i*i+r.m*m)) ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.low (by decide)
 obtain ⟨de,pol⟩:=s.z rfl
 have az:=v.z (by omega)
 have tz:=v.t2 hj
 clear s v
 by_cases d12m:8*a+20*ρ-8*τ=-12
 · have aa:a≤H+2:=by omega
   by_cases nt:τ=0
   ·omega
   have p:2≤τ:=by omega
   rw[if_pos (by omega:0<τ)] at hy
   have ev:a%2=0:=by omega
   have lim:a≤H+1:=by omega
   by_cases t2:τ=2
   ·have low:8≤a:=by omega
    omega
   have t4:4≤τ:=by omega
   omega
 by_cases d8m:8*a+20*ρ-8*τ=-8
 · obtain ⟨u,h⟩:2∣ρ-0:=by omega
   have e:ρ=2*u+0:=by omega
   subst ρ
   have e:a=τ-5*u+(-1):=by omega
   subst a
   clear h
   omega
 by_cases d4m:8*a+20*ρ-8*τ=-4
 · obtain ⟨u,h⟩:2∣ρ-1:=by omega
   have e:ρ=2*u+1:=by omega
   subst ρ
   have e:a=τ-5*u+(-3):=by omega
   subst a
   clear h
   omega
 by_cases d0p:8*a+20*ρ-8*τ=0
 · obtain ⟨u,h⟩:2∣ρ-0:=by omega
   have e:ρ=2*u+0:=by omega
   subst ρ
   have e:a=τ-5*u+(0):=by omega
   subst a
   clear h
   omega
 by_cases d4p:8*a+20*ρ-8*τ=4
 · obtain ⟨u,h⟩:2∣ρ-1:=by omega
   have e:ρ=2*u+1:=by omega
   subst ρ
   have e:a=τ-5*u+(-2):=by omega
   subst a
   clear h
   omega
 by_cases d8p:8*a+20*ρ-8*τ=8
 · obtain ⟨u,h⟩:2∣ρ-0:=by omega
   have e:ρ=2*u+0:=by omega
   subst ρ
   have e:a=τ-5*u+(1):=by omega
   subst a
   clear h
   omega
 have big:12≤8*a+20*ρ-8*τ:=by clear * - de d12m d8m d4m d0p d4p d8p;omega
 clear * - ha ht mh pol big nn hy
 grind -ring (liaSteps:=1000)
private theorem costTwin1 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 1 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 1 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 1+(r.i*i+r.m*m)) ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.low (by decide)
 obtain ⟨de,pol,pos,first,tr⟩:=s.o rfl
 have oi:=s.one rfl
 have az:=v.z (by omega)
 have tz:=v.t2 hj
 clear s v
 by_cases d8m:8*a+20*ρ-8*τ=-8
 · by_cases nt:τ=0
   ·clear * - nt d8m pos
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8m nn hy pos ha mh az dv tz tt
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d8m;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-1):=by clear * - d8m;omega
   subst a
   clear h d8m
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: -4≤8*a+20*ρ-8*τ:=by clear * - de d8m;omega
 clear d8m
 by_cases d4m:8*a+20*ρ-8*τ=-4
 · by_cases nt:τ=0
   ·clear * - nt d4m hy ha first nn az pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4m ha nn hy pol dv first mh az tz tt
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - d4m;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-3):=by clear * - d4m;omega
   subst a
   clear h d4m
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: 0≤8*a+20*ρ-8*τ:=by clear * - de d4m;omega
 clear d4m
 by_cases d0p:8*a+20*ρ-8*τ=0
 · by_cases nt:τ=0
   ·clear * - nt d0p hy nn mh pol ha az dv tz tt
    obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d0p;omega
    have e:ρ=2*u+0:=by clear * - h;omega
    subst ρ
    have e:a=τ-5*u+(0):=by clear * - d0p;omega
    subst a
    clear h d0p
    by_cases remote:u< -3
    ·omega
    have hi:u≤2:=by omega
    have lo: -3≤u:=by omega
    interval_cases u <;> omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d0p nn mh ha hy pol dv az
   omega
 have de: 4≤8*a+20*ρ-8*τ:=by clear * - de d0p;omega
 clear d0p
 by_cases d4p:8*a+20*ρ-8*τ=4
 · by_cases nt:τ=0
   ·clear * - nt d4p pol hy mh nn
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4p pol hy mh nn dv ha az tz tt
   obtain ⟨u,h⟩:2∣ρ-1:=by clear * - d4p;omega
   have e:ρ=2*u+1:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(-2):=by clear * - d4p;omega
   subst a
   clear h d4p
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: 8≤8*a+20*ρ-8*τ:=by clear * - de d4p;omega
 clear d4p
 by_cases d8p:8*a+20*ρ-8*τ=8
 · by_cases nt:τ=0
   ·clear * - nt d8p nn hy pol mh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8p hy nn pol tt mh ha az dv tz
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
   ·clear * - nt d12p pol mh hy nn
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d12p nn mh pol hy
   omega
 have big:16≤8*a+20*ρ-8*τ:=by clear * - de d12p;omega
 clear * - ha ht mh pol big nn hy
 grind -ring (liaSteps:=1000)

private theorem costTwin2 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 2 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 2 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 2+(r.i*i+r.m*m)) ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩:=by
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
 have az:=v.z (by omega)
 have tz:=v.t2 hj
 clear s v
 by_cases d0p:8*a+20*ρ-8*τ=0
 · by_cases nt:τ=0
   ·clear * - nt d0p nn pos mh hy
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d0p hy ha pos nn mh az dv tz tt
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
   ·clear * - nt d4p tt nn mh hy pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4p tz mh az tt hy sh nn
   omega
 have de: 8≤8*a+20*ρ-8*τ:=by clear * - de d4p;omega
 clear d4p
 by_cases d8p:8*a+20*ρ-8*τ=8
 · by_cases nt:τ=0
   ·clear * - nt d8p mh nn hy pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8p mh nn hy sh ha
   omega
 have de: 12≤8*a+20*ρ-8*τ:=by clear * - de d8p;omega
 clear d8p
 by_cases d12p:8*a+20*ρ-8*τ=12
 · by_cases nt:τ=0
   ·clear * - nt d12p mh pol nn hy
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d12p sh nn az mh hy
   omega
 have de: 16≤8*a+20*ρ-8*τ:=by clear * - de d12p;omega
 clear d12p
 by_cases d16p:8*a+20*ρ-8*τ=16
 · by_cases nt:τ=0
   ·clear * - nt d16p pol nn mh hy
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d16p mh sh nn hy
   omega
 have de: 20≤8*a+20*ρ-8*τ:=by clear * - de d16p;omega
 clear d16p
 by_cases d20p:8*a+20*ρ-8*τ=20
 · by_cases nt:τ=0
   ·clear * - nt d20p hy nn mh pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d20p nn hy sh mh
   omega
 have big:24≤8*a+20*ρ-8*τ:=by clear * - de d20p;omega
 clear * - ha ht mh pol big nn hy
 grind -ring (liaSteps:=1000)

private theorem costTwin3 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 3 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 3 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 3+(r.i*i+r.m*m)) ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have hy:=s.node (by decide)
 have mh:=s.mid (by decide)
 obtain ⟨de,simple,tr⟩:=s.tri rfl
 have az:=v.z (by omega)
 have tz:=v.t2 hj
 clear s v
 grind -ring (liaSteps:=4000)
private theorem costTwin4 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 4 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 4 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 4+(r.i*i+r.m*m)) ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩:=by
 norm_num [Rate.pen,Rate.node,Mix.eval]
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have nn:=s.nn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,de,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,_,_,_⟩:=s.extra rfl
 have az:=v.z (by omega)
 have tz:=v.t2 hj
 clear s v
 by_cases d0p:8*a+20*ρ-8*τ=0
 · by_cases nt:τ=0
   ·clear * - nt d0p mh nn e0 yh az
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d0p dv yu nn pos ha
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d0p;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(0):=by clear * - d0p;omega
   subst a
   clear h d0p
   obtain ⟨τ,rfl⟩:=dv
   omega
 have de: 4≤8*a+20*ρ-8*τ:=by clear * - de d0p;omega
 clear d0p
 by_cases d4p:8*a+20*ρ-8*τ=4
 · by_cases nt:τ=0
   ·clear * - nt d4p pol yh az nn mh tt
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d4p yu dv ha mh nn az pol
   omega
 have de: 8≤8*a+20*ρ-8*τ:=by clear * - de d4p;omega
 clear d4p
 by_cases d8p:8*a+20*ρ-8*τ=8
 · by_cases nt:τ=0
   ·clear * - nt d8p yh mh pol nn
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d8p nn mh yu e2 tz az dv pol tt ha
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
   ·clear * - nt d12p mh yh pol nn
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d12p mh yu pol tt nn az
   omega
 have de: 16≤8*a+20*ρ-8*τ:=by clear * - de d12p;omega
 clear d12p
 by_cases d16p:8*a+20*ρ-8*τ=16
 · by_cases nt:τ=0
   ·clear * - nt d16p nn mh pol yh
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d16p yu mh tt pol nn ha az dv tz
   obtain ⟨u,h⟩:2∣ρ-0:=by clear * - d16p;omega
   have e:ρ=2*u+0:=by clear * - h;omega
   subst ρ
   have e:a=τ-5*u+(2):=by clear * - d16p;omega
   subst a
   clear h d16p
   by_cases high:6≤τ
   ·omega
   by_cases remote:u< -3
   ·omega
   have hi:u≤2:=by omega
   have lo: -3≤u:=by omega
   interval_cases u <;> omega
 have de: 20≤8*a+20*ρ-8*τ:=by clear * - de d16p;omega
 clear d16p
 by_cases d20p:8*a+20*ρ-8*τ=20
 · by_cases nt:τ=0
   ·clear * - nt d20p yh mh nn pol
    omega
   have pt:0<τ:=by clear * - ht nt;omega
   clear * - pt d20p mh nn yu pol
   omega
 have big:24≤8*a+20*ρ-8*τ:=by clear * - de d20p;omega
 clear * - ha ht mh pol big nn yl yh
 grind -ring (liaSteps:=1000)

theorem smallTwin65 {j:ℕ} (hj:2≤j):Check65 ⟨7916553,40226087,-3558511,-1619450,-36664452,56476238,0⟩ ⟨170549506,83508235,99166283,22121118,1623676,3468383,0⟩ 2 j:=by
 intro k a H ρ τ y t φ i m s dv v
 have lim:=s.kind
 interval_cases k
 ·exact costTwin0 (j:=j) hj s dv v
 ·exact costTwin1 (j:=j) hj s dv v
 ·exact costTwin2 (j:=j) hj s dv v
 ·exact costTwin3 (j:=j) hj s dv v
 ·exact costTwin4 (j:=j) hj s dv v
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
