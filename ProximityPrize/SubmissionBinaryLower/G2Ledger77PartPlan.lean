import ProximityPrize.SubmissionBinaryLower.CrossEven73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 34000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
open Guard77 Residual6477
/-- At the outer unpaid-family test, keep the same denominator and the
    exceptional count. The coefficient of the exceptional count is positive. -/
theorem gplanep111 (f:Family) (d:Domain f.pt) :
 let x:=f.pt;
 -27954396444101076876+100000000000000*x.t-12533808039721*x.z+213114567903157*x.n+106540256901477*x.m-104832711405223*x.v<=0\/f.Paid:=by
 dsimp only
 apply or_iff_not_imp_left.mpr
 intro bad
 rcases f.base d with paid|hs
 ·exact paid
 apply f.redeem p111.ticket_ok rfl d hs
 have e:=d.nn.2.2.2.2.2.1
 dsimp only [p111.ticket,Row.eval]
 omega
namespace Band
private def p27:Plan:={ gapp185.plan with T:=740875104 }
private def q27:Quote:=
 ⟨p27,fun q => ⟨true,780,10738544228,149,159,428006,8010143842,if q=1 then 18746590918 else 33489206176,0,0⟩,70000,
  ⟨100000000000000,214279257428780,107122542285925,-109750460273778,-12435042830064,12739266547,0,-27974281586997084663⟩⟩
private theorem ok:Checked q27:=by
 have v:=gapp185.q28_ok.valid
 refine ⟨⟨v.base,v.depth,v.degree,v.room,v.refundEq,by decide +kernel,
  v.deficit,v.weightCap,v.tailL,v.tailU⟩,rfl,rfl,?_,gapp185.q28_ok.space,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 intro q hq
 have rd:inputs p27=⟨![33747122,245434383706,4050134192,257356310037120894,2296724379766463619364,55626550762661388148,53049671753616,5865608416816],
 ![33723889,245181106182,4045940784,257090729607890115,2293565849691563255330,55549865296009672060,52976538712304,5857512341840],
 (30733800946,112626126591344,30725961030,112584204793880),
 (30733800946,112626126591344,30707892386,112498653100748),
 (30769965197,112797422694706,30725961030,112584204793880),
 (59976311157,270877638177588,59908734980,270470777556260),
 (61456230771,279825499102014,61361459456,279250181741140)⟩:=
  readAll 3844 2896 1333 1390 2 11650 _ (by decide +kernel)
 change Corners p27 (inputs p27) q27.row q
 rw [rd]
 rcases hq with rfl|rfl <;> decide +kernel
end Band
/-- The gap and cross inequalities are Fits60.gap and StableGuard63.crossEven73
    at the integral coordinates of this family. -/
theorem ggapp185 (f:Family) (d:Domain f.pt)
 (wide:f.pt.t+(f.pt.n+f.pt.m)<=106850+f.pt.z)
 (cross:1000000*f.pt.t+2143824*f.pt.n+1071734*f.pt.m-1075335*f.pt.v-123822*f.pt.z < 279861165893) :
 let x:=f.pt;
 -27941815116840936427+99892962653388*x.t-12435131750263*x.z+213850243386485*x.n+106907953621752*x.m-109536416281555*x.v<=0\/f.Paid:=by
 dsimp only
 apply or_iff_not_imp_left.mpr
 intro bad
 rcases f.base d with paid|hs
 ·exact paid
 obtain ⟨_,nn,mn,vn,zn,en,_⟩:=d.nn
 let g:=f.pt.t+4*f.pt.n+2*f.pt.m-2*f.pt.v-235920
 have lo:67500<=g:=by unfold g;omega
 clear cross wide
 by_cases h70000:g<=70000
 ·apply f.redeemBand Band.ok d hs h70000
  dsimp only [Band.q27,Row.eval]
  dsimp only [g] at *
  omega
 by_cases h72500:g<=72500
 ·apply f.redeemBand gapp185.q28_ok d hs h72500
  dsimp only [gapp185.q28,Row.eval]
  dsimp only [g] at *
  omega
 by_cases h75000:g<=75000
 ·apply f.redeemBand gapp185.q29_ok d hs h75000
  dsimp only [gapp185.q29,Row.eval]
  dsimp only [g] at *
  omega
 by_cases h77500:g<=77500
 ·apply f.redeemBand gapp185.q30_ok d hs h77500
  dsimp only [gapp185.q30,Row.eval]
  dsimp only [g] at *
  omega
 by_cases h80000:g<=80000
 ·apply f.redeemBand gapp185.q31_ok d hs h80000
  dsimp only [gapp185.q31,Row.eval]
  dsimp only [g] at *
  omega
 apply f.redeem gapp185.q33_ok rfl d hs
 dsimp only [gapp185.q33,Row.eval]
 dsimp only [g] at *
 omega
namespace Band8
private structure Rate where
 T:ℕ
 h:ℕ
 a:ℕ
 s:ℕ
 p:ℕ
 m:ℕ
 c:ℕ
 j:ℕ
 k:ℕ
private def offer (lo hi:ℕ) (r:Rate):Quote:=
 ⟨{gaph8.plan with T:=r.T},
  fun q => ⟨true,r.h,r.a,r.s,r.p,r.m,r.c,if q=1 then r.j else r.k,0,0⟩,hi,
  ⟨100000000000000,210184394018602,105072482250317,-103744210207672,-13090846156461,0,0,
   -27811779808034820451-95766583438*(235920+(lo:ℤ))⟩⟩
private def data:Data:=
 ⟨![26945359,172457035872,3120956704,180834100626252735,1416411854519133426720,37548498068971205640,35809078304544,4143851585760],
  ![26924594,172256823195,3117432191,180624162659490104,1414213584279295289355,37491384477095020451,35754610477987,4137613196865],
  (20819402895,67393055169720,20813632635,67365335476650),
  (20819402895,67393055169720,20799482159,67306514009657),
  (20847727786,67510848517200,20813632635,67365335476650),
  (42188139186,169504419229100,42134626560,169217935549125),
  (26874584248,93732098513592,26818287545,93473392628945)⟩
private theorem read (a b:ℕ) (r:Rate):inputs (offer a b r).p=data:=
 readAll 3329 2655 1227 398 2 10146 data (by decide +kernel)
private abbrev Test (a b:ℕ) (r:Rate):=
 let q:=offer a b r
 1000000<=r.T/\q.priced 1/\q.priced 2/\Corners q.p data q.row 1/\Corners q.p data q.row 2
private theorem pay (f:Family) (d:Domain f.pt) (hs:saved.eval f.pt<=0)
 (bad : ¬ (-27811779808034820451+99904233416562*f.pt.t-13090846156461*f.pt.z+209801327684850*f.pt.n+104880949083441*f.pt.m-103552677040796*f.pt.v<=0))
 (a b:ℕ) (r:Rate)
 (lo:a<=f.pt.t+4*f.pt.n+2*f.pt.m-2*f.pt.v-235920)
 (hi:f.pt.t+4*f.pt.n+2*f.pt.m-2*f.pt.v-235920<=b\/b=82300)
 (pass:Test a b r):f.Paid:=by
 obtain ⟨ht,h1,h2,c1,c2⟩:=pass
 have v:=gaph8.q29_ok.valid
 have ok:Checked (offer a b r):=by
  refine ⟨⟨v.base,v.depth,v.degree,v.room,v.refundEq,?_,v.deficit,v.weightCap,v.tailL,v.tailU⟩,
   gaph8.q29_ok.rate,gaph8.q29_ok.full,?_,gaph8.q29_ok.space,?_⟩
  ·exact le_trans (by decide:10146+42*2655+2*(3329+1227+398+2)+42<=1000000) ht
  ·rintro q (rfl|rfl)
   ·exact h1
   exact h2
  ·intro q hq
   rw [read]
   rcases hq with rfl|rfl
   ·exact c1
   exact c2
 have pos:0 < (offer a b r).row.eval f.pt:=by
  dsimp only [offer,Row.eval]
  clear * - lo bad
  omega
 rcases hi with h|h
 ·exact f.redeemBand ok d hs h pos
 exact f.redeem ok h d hs pos
end Band8
theorem ggaph8 (f:Family) (d:Domain f.pt)
 (wide:f.pt.t+(f.pt.n+f.pt.m)<=106850+f.pt.z)
 (size:4*f.pt.t+5*(f.pt.n+f.pt.m)<=1048577+f.pt.z) :
 -27811779808034820451+99904233416562*f.pt.t-13090846156461*f.pt.z+209801327684850*f.pt.n+104880949083441*f.pt.m-103552677040796*f.pt.v<=0\/f.Paid:=by
 apply or_iff_not_imp_left.mpr
 intro bad
 rcases f.base d with paid|hs
 ·exact paid
 let g:=f.pt.t+4*f.pt.n+2*f.pt.m-2*f.pt.v-235920
 have lo:61000<=g:=by
  obtain ⟨_,nn,mn,vn,_,_,_⟩:=d.nn
  unfold g
  omega
 have pay:=Band8.pay f d hs bad
 by_cases h0:g<=62500
 ·exact pay 61000 62500 ⟨903501133,639,10591932233,134,188,427977,6568757209,17158592290,31033896850⟩ lo (.inl h0) (by decide +kernel)
 by_cases h1:g<=65000
 ·exact pay 62500 65000 ⟨869083952,665,10834495567,131,181,427984,6828843579,17661241994,31909153073⟩ (by omega) (.inl h1) (by decide +kernel)
 by_cases h2:g<=67500
 ·exact pay 65000 67500 ⟨837191963,690,10834495567,131,175,427990,7088938000,17921336415,32299294705⟩ (by omega) (.inl h2) (by decide +kernel)
 by_cases h3:g<=70000
 ·exact pay 67500 70000 ⟨807557200,715,11175739522,127,169,427996,7349025129,18522667499,33371913308⟩ (by omega) (.inl h3) (by decide +kernel)
 by_cases h4:g<=72500
 ·exact pay 70000 72500 ⟨779948861,741,10917837840,130,164,428001,7609122738,18524863426,33246256358⟩ (by omega) (.inl h4) (by decide +kernel)
 by_cases h5:g<=75000
 ·exact pay 72500 75000 ⟨754165227,766,11002472242,129,159,428006,7869214271,18869589361,33805662461⟩ (by omega) (.inl h5) (by decide +kernel)
 by_cases h6:g<=77500
 ·exact pay 75000 77500 ⟨730031332,791,10671570821,133,155,428010,8129318715,18798792384,33534016285⟩ (by omega) (.inl h6) (by decide +kernel)
 by_cases h7:g<=80000
 ·exact pay 77500 80000 ⟨707394118,817,11088429056,128,150,428015,8389398701,19475730605,34757852735⟩ (by omega) (.inl h7) (by decide +kernel)
 exact pay 80000 82300 ⟨687772894,840,10671570821,133,147,428018,8628699170,19298172839,34283086967⟩ (by omega) (.inr rfl) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
