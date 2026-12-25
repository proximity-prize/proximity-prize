import ProximityPrize.SubmissionBinaryLower.BetaMini65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
private theorem costWidth0 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 0 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 0 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 0+(r.i*i+r.m*m)) ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩:=by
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
 grind -ring (liaSteps:=4000)
private theorem costWidth1 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 1 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 1 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 1+(r.i*i+r.m*m)) ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩:=by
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
 grind -ring (liaSteps:=4000)
private theorem costWidth2 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 2 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 2 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 2+(r.i*i+r.m*m)) ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩:=by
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
 grind -ring (liaSteps:=4000)
private theorem costWidth3 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 3 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 3 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 3+(r.i*i+r.m*m)) ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩:=by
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
private theorem costWidth4 {j:ℕ} (hj:2≤j) {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t 0 i m) (dv:2∣τ)
 (v:Mini65 j 4 a H ρ τ y t φ):
 (fun (p:Mix) (r:Rate) => r.den*(a%2)+r.pen 4 a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-2)) φ+r.node 4+(r.i*i+r.m*m)) ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩:=by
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
 grind -ring (liaSteps:=4000)
theorem smallWidth65 {j:ℕ} (hj:2≤j):Check65 ⟨292125000,0,0,233700000,467400000,0,0⟩ ⟨4665230047,2143941238,2601858607,791972716,0,376527284,0⟩ 2 j:=by
 intro k a H ρ τ y t φ i m s dv v
 have lim:=s.kind
 interval_cases k
 ·exact costWidth0 (j:=j) hj s dv v
 ·exact costWidth1 (j:=j) hj s dv v
 ·exact costWidth2 (j:=j) hj s dv v
 ·exact costWidth3 (j:=j) hj s dv v
 ·exact costWidth4 (j:=j) hj s dv v
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
