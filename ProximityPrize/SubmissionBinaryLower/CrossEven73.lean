import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace Guard77
theorem uniformGap {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap:∀ i,f.k i<=3) (many:ubx.A<=Az.card):
 G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
  2*count f.k 3-235920:=by
 have split (i:I):
  2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
   (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i<;>decide
 have forced:=uld.upI d
 have one (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have third:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d cap
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  third,show (three f).card=count f.k 3 from rfl]
 have manyZ:(1476740:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 omega
theorem Family.redeemBand (b:Family) {g:Quote} (c:Checked g) (d:Domain b.pt)
 (hs:saved.eval b.pt<=0) (low:b.pt.t+4*b.pt.n+2*b.pt.m-2*b.pt.v-235920<=g.cut)
 (h:0 < g.row.eval b.pt):b.Paid:=by
 have cap (z:K) (hz:z∈b.S):G_val b.f.WF b.f.k (b.Az z)<=(g.cut:ℤ):=by
  obtain ⟨dz⟩:=b.native z hz
  exact (uniformGap dz b.kcap (dz.fitSet ▸ dz.D.hAz_card)).trans low
 have pass:=c.pass (x:=b.pt) b.hq d hs h
 have paid:=markPass (p:=g.p) (q:=b.q) (x:={b.pt with N:=(udc b.f).card})
  (Int.natCast_nonneg _) pass
 have price:=c.price b.q b.hq
 unfold Quote.priced at price
 rw [<- c.rate] at price
 unfold Paid
 rw [<- c.rate]
 exact g.p.payMarked c.valid g.cut g.bill (by unfold Quote.bill;omega)
  g.wit b.hq price b.f b.window b.kcap b.hi b.n3 b.d b.red b.S b.P b.Az b.native cap pass.1 paid
end Guard77
namespace Guard77
namespace p141
def plan:Plan:=⟨3931,2864,1325,485,1,11894,639449739,24937294667,236279123,5936200000000000000,151414389575,5730,42284535⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![34073228,251417833308,3917376336,263630405776589708,2390963079295785633888,54739735807523987116,52203937936304,5610663795920],
  ![34049879,251160422176,3913275088,263360490949307679,2387707497204165668256,54663961600199082596,52131673940816,5602833144496],
  (32063383434,118819861050500,32055085310,118775442034612),
  (32063383434,118819861050500,32036672289,118686962485386),
  (32081807182,118908416541648,32036672289,118686962485386),
  (61500041884,280106219114700,61431367595,279689182266430),
  (41671313944,167273644865060,41596801413,166877477512740)⟩
private theorem readData:inputs plan=values:=
 readAll 3931 2864 1325 485 1 11894 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,903,10639886691,150,140,428025,9280363648,(if q=1 then 19918153187 else 35197220690),0,0⟩,82300,
  ⟨100000000000000,216273873576057,108120214454558,-106137646562888,-12045386712742,7034698033,0,-28058915716688833366⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2864) (b:=2361201808) (c:=2863074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p141
namespace p156
def plan:Plan:=⟨3788,2839,1310,770,2,11486,643490508,24453753031,234793547,5936200000000000000,143003504455,11364,81420226⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![32617337,233613524074,3815701880,244961254713736867,2153533566968626155254,51636539320892079850,49244496049400,5417344255720],
  ![32594496,233368444881,3811671919,244704270847651230,2150523913685779914557,51564017585259842993,49175333855879,5409716881921],
  (29297400554,105611863281142,29289773413,105571807006015),
  (29297400554,105611863281142,29272297478,105490365526862),
  (29332378935,105774932709420,29289773413,105571807006015),
  (57073666569,253538436007872,57008296615,253151303613447),
  (44443243959,181979171377452,44365851014,181558614903886)⟩
private theorem readData:inputs plan=values:=
 readAll 3788 2839 1310 770 2 11486 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,897,10944259022,143,140,428025,9222131958,(if q=1 then 20164293828 else 35718616894),0,0⟩,82300,
  ⟨100000000000000,214431051217032,107198205012469,-105736127009391,-12364502916578,13257798447,0,-27990005967608868836⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2839) (b:=2332369402) (c:=2838074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p156
namespace gaph24
def plan:Plan:=⟨4003,2897,1341,409,1,12121,717217234,25287951435,238995023,5936200000000000000,158340909234,5796,43525062⟩
private theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![35123495,263733541566,4054329048,276544347479965301,2553256796327521394253,57688635690469841820,55016231074560,5873708683752],
  ![35099787,263467774654,4050132744,276265670992099906,2549836662706368522004,57609816004355647956,54941062681008,5865604221960],
  (33689790407,126854633322599,33681164230,126807810953852),
  (33689790407,126854633322599,33662169707,126715002864238),
  (33708795834,126947519849892,33662169707,126715002864238),
  (64382701664,297757976996612,64311904617,297321408199818),
  (41946521670,168848376857956,41871564021,168448983034164)⟩
private theorem readData:inputs plan=values:=
 readAll 4003 2897 1341 409 1 12121 values (by decide +kernel)
def q28:Quote:=
 ⟨plan,fun q => ⟨true,805,10647461457,152,155,428010,8274288456,(if q=1 then 18919652761 else 33703258103),0,0⟩,72500,
  ⟨100000000000000,216431071268102,108199118787606,-106278067214746,-11955857549944,7096014069,0,-28077232279456812511⟩⟩
theorem q28_ok:Checked q28:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2897) (b:=2389785942) (c:=2896074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) q28.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
def p29:Plan:=⟨4003,2897,1341,409,1,12121,693427452,25287951435,238995023,5936200000000000000,158340909234,5796,43525062⟩
private theorem v29:p29.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [p29];omega)
private theorem read29:inputs p29=values:=readData
def q29:Quote:=
 ⟨p29,fun q => ⟨true,832,11009620010,147,150,428015,8558081376,(if q=1 then 19565604234 else 34853264588),0,0⟩,75000,
  ⟨100000000000000,216431104404938,108199138358899,-106278075153515,-11955874805071,7101945738,0,-28077490951789516533⟩⟩
theorem q29_ok:Checked q29:=by
 refine ⟨v29,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=p29) (a:=2897) (b:=2389785942) (c:=2896074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners p29 (inputs p29) q29.row q
  rw [read29]
  rcases hq with rfl|rfl <;> decide +kernel
end gaph24
namespace gapp185
def plan:Plan:=⟨3844,2896,1333,1390,2,11650,715526807,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩
private theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![33747122,245434383706,4050134192,257356310037120894,2296724379766463619364,55626550762661388148,53049671753616,5865608416816],
  ![33723889,245181106182,4045940784,257090729607890115,2293565849691563255330,55549865296009672060,52976538712304,5857512341840],
  (30733800946,112626126591344,30725961030,112584204793880),
  (30733800946,112626126591344,30707892386,112498653100748),
  (30769965197,112797422694706,30725961030,112584204793880),
  (59976311157,270877638177588,59908734980,270470777556260),
  (61456230771,279825499102014,61361459456,279250181741140)⟩
private theorem readData:inputs plan=values:=
 readAll 3844 2896 1333 1390 2 11650 values (by decide +kernel)
def q28:Quote:=
 ⟨plan,fun q => ⟨true,807,10884646871,147,154,428011,8293844504,(if q=1 then 19176394223 else 34206962455),0,0⟩,72500,
  ⟨100000000000000,214279289460711,107122561326427,-109750466513626,-12435060902717,12745167760,0,-27974548845648648176⟩⟩
theorem q28_ok:Checked q28:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2896) (b:=2373162332) (c:=2895074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) q28.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
def p29:Plan:=⟨3844,2896,1333,1390,2,11650,691855170,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩
private theorem v29:p29.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [p29];omega)
private theorem read29:inputs p29=values:=readData
def q29:Quote:=
 ⟨p29,fun q => ⟨true,834,10666953933,150,150,428015,8577558573,(if q=1 then 19242415354 else 34197147682),0,0⟩,75000,
  ⟨100000000000000,214279321493350,107122580367351,-109750472753612,-12435078975770,12751069104,0,-27974816110333531649⟩⟩
theorem q29_ok:Checked q29:=by
 refine ⟨v29,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=p29) (a:=2896) (b:=2373162332) (c:=2895074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners p29 (inputs p29) q29.row q
  rw [read29]
  rcases hq with rfl|rfl <;> decide +kernel
def p30:Plan:=⟨3844,2896,1333,1390,2,11650,669699547,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩
private theorem v30:p30.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [p30];omega)
private theorem read30:inputs p30=values:=readData
def q30:Quote:=
 ⟨p30,fun q => ⟨true,862,11111410347,144,145,428020,8861246641,(if q=1 then 19970559836 else 35511592613),0,0⟩,77500,
  ⟨100000000000000,214279353526129,107122599408357,-109750478993626,-12435097048901,12756970473,0,-27975083376289962938⟩⟩
theorem q30_ok:Checked q30:=by
 refine ⟨v30,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=p30) (a:=2896) (b:=2373162332) (c:=2895074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners p30 (inputs p30) q30.row q
  rw [read30]
  rcases hq with rfl|rfl <;> decide +kernel
def p31:Plan:=⟨3844,2896,1333,1390,2,11650,648918386,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩
private theorem v31:p31.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [p31];omega)
private theorem read31:inputs p31=values:=readData
def q31:Quote:=
 ⟨p31,fun q => ⟨true,889,11189112517,143,141,428024,9144949442,(if q=1 then 20331964807 else 36092551154),0,0⟩,80000,
  ⟨100000000000000,214279385559737,107122618449857,-109750485233801,-12435115122501,12762871996,0,-27975350649286570818⟩⟩
theorem q31_ok:Checked q31:=by
 refine ⟨v31,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=p31) (a:=2896) (b:=2373162332) (c:=2895074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners p31 (inputs p31) q31.row q
  rw [read31]
  rcases hq with rfl|rfl <;> decide +kernel
def p33:Plan:=⟨3844,2896,1333,1390,2,11650,630907127,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩
private theorem v33:p33.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [p33];omega)
private theorem read33:inputs p33=values:=readData
def q33:Quote:=
 ⟨p33,fun q => ⟨true,915,10884646871,147,138,428027,9405966275,(if q=1 then 20288515994 else 35875145112),0,0⟩,82300,
  ⟨100000000000000,214279415030745,107122635968089,-109750490974779,-12435131750263,12768301412,0,-27975596541279888218⟩⟩
theorem q33_ok:Checked q33:=by
 refine ⟨v33,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=p33) (a:=2896) (b:=2373162332) (c:=2895074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners p33 (inputs p33) q33.row q
  rw [read33]
  rcases hq with rfl|rfl <;> decide +kernel
end gapp185
end Guard77
namespace uAQg
open Guard77
def Win (x:Point):Prop:=
 0 < p141.ticket.row.eval x\/
 0 < p156.ticket.row.eval x\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=72500/\0 < gaph24.q28.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=72500/\0 < gapp185.q28.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=75000/\0 < gaph24.q29.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=75000/\0 < gapp185.q29.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=77500/\0 < gapp185.q30.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=80000/\0 < gapp185.q31.row.eval x)\/
 0 < gapp185.q33.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2143824,-1071734,1075335,123822,0,0,279861165893⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp141,hp156,hgaph24q28,hgapp185q28,hgaph24q29,hgapp185q29,hgapp185q30,hgapp185q31,hgapp185q33⟩:=bad
 by_cases low72500:x.t+4*x.n+2*x.m-2*x.v-235920<=72500
 ·exact Row.reject d.nn
   (Row.combine 744078905749367090064916 (hgapp185q28 low72500)
   (Row.combine 55776917467325881876481 (hgaph24q28 low72500)
   (Row.combine 878823624782373302327938 hp156
   (Row.times 167867944799906627426933500000000 h)))) (by decide +kernel)
 by_cases low75000:x.t+4*x.n+2*x.m-2*x.v-235920<=75000
 ·have hg:(band 72500).eval x<=0:=by
   dsimp only [band,Row.eval]
   omega
  exact Row.reject d.nn
   (Row.combine 40197202072203546153089622357903347000000 hg
   (Row.combine 459176419875362896430953912856 (hgapp185q29 low75000)
   (Row.combine 47349299745475725075073060332 (hgaph24q29 low75000)
   (Row.combine 512619908922948395967004051033 hp156
   (Row.times 101874365652306498201150012799742096653 h))))) (by decide +kernel)
 by_cases low77500:x.t+4*x.n+2*x.m-2*x.v-235920<=77500
 ·have hg:(band 75000).eval x<=0:=by
   dsimp only [band,Row.eval]
   omega
  exact Row.reject d.nn
   (Row.combine 78522375508634558741050187208080363000000 hg
   (Row.combine 649491123876307925233600121300 (hgapp185q30 low77500)
   (Row.combine 687125142014208532952266332101 hp156
   (Row.combine 94767194670237803257945899508 hp141
   (Row.times 143059823680566791585640185103691919637 h))))) (by decide +kernel)
 by_cases low80000:x.t+4*x.n+2*x.m-2*x.v-235920<=80000
 ·have hg:(band 77500).eval x<=0:=by
   dsimp only [band,Row.eval]
   omega
  exact Row.reject d.nn
   (Row.combine 78601087189647653037799900742566777000000 hg
   (Row.combine 649491123876307925233600121300 (hgapp185q31 low80000)
   (Row.combine 687033630513889899919139395379 hp156
   (Row.combine 94835791629063858757118576132 hp141
   (Row.times 143057453514736520737948009380357433223 h))))) (by decide +kernel)
 ·have hg:(band 80000).eval x<=0:=by
   dsimp only [band,Row.eval]
   omega
  exact Row.reject d.nn
   (Row.combine 15734700430789813254776329317135699000000 hg
   (Row.combine 129898224775261585046720024260 hgapp185q33
   (Row.combine 137389887936064128935752872193 hp156
   (Row.combine 18979780204193370174923538564 hp141
   (Row.times 28611054591121118602484867172382864301 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:279861165893<=1000000*t+2143824*n₀+1071734*n₁-1075335*n₃-123822*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQg
namespace uAQg
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h|h|h|h|h|h
 ·exact b.redeem p141.ticket_ok rfl d hs h
 ·exact b.redeem p156.ticket_ok rfl d hs h
 ·exact b.redeemBand gaph24.q28_ok d hs h.1 h.2
 ·exact b.redeemBand gapp185.q28_ok d hs h.1 h.2
 ·exact b.redeemBand gaph24.q29_ok d hs h.1 h.2
 ·exact b.redeemBand gapp185.q29_ok d hs h.1 h.2
 ·exact b.redeemBand gapp185.q30_ok d hs h.1 h.2
 ·exact b.redeemBand gapp185.q31_ok d hs h.1 h.2
 ·exact b.redeem gapp185.q33_ok rfl d hs h
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact dispatch77 ⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩ pass.1 pass.2
theorem pay77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:279861165893<=1000000*((f.WF:ℤ)-5242874)+2143824*(count f.k 0:ℤ)+1071734*(count f.k 1:ℤ)-1075335*(count f.k 3:ℤ)-123822*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAQg
namespace Guard77
namespace p111
def plan:Plan:=⟨3842,2926,1357,536,2,11678,624480253,24970663063,241953647,5936200000000000000,155100289435,11712,85547383⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![34178594,249563550931,4177287807,261686050422732760,2343709341713858329475,57561290014572440943,54894784999747,6112417989601],
  ![34155213,249307440681,4173007069,261417499668617175,2340502470503648155575,57482612528217601725,54819752218231,6104067694725],
  (30932134492,113712854243513,30924332103,113670864388557),
  (30932134492,113712854243513,30906131836,113584516188460),
  (30968562101,113885744613109,30924332103,113670864388557),
  (61029325176,277242258041124,60960949078,276828200084792),
  (41532368240,166784288656777,41457736075,166387944579150)⟩
private theorem readData:inputs plan=values:=
 readAll 3842 2926 1357 536 2 11678 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,924,10798065609,148,137,428028,9502720444,(if q=1 then 20298688901 else 35847113783),0,0⟩,82300,
  ⟨100000000000000,213114567903157,106540256901477,-104832711405223,-12533808039721,12639528598,0,-27954396444101076876⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2926) (b:=2416643696) (c:=2925074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p111
namespace p153
def plan:Plan:=⟨3581,2879,1326,442,1,10898,636136786,23964694987,237513623,5936200000000000000,138262662005,5760,39680640⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![31383671,216178573848,3979239360,226679402903716031,1909920762262495014408,51479636296754665200,49094861968320,5729111423040],
  ![31361258,215945784355,3975095039,226435305709032096,1907169713905254428755,51407264160453303163,49025842443507,5721157088641],
  (26066954589,91028758634520,26060294265,90994161189702),
  (26066954589,91028758634520,26043821329,90920352421961),
  (26083437567,91102634291058,26043821329,90920352421961),
  (52982520942,229697072488408,52920214079,229337179190986),
  (33913708764,127867435209792,33847924229,127540716669241)⟩
private theorem readData:inputs plan=values:=
 readAll 3581 2879 1326 442 1 10898 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,907,11114054582,138,138,428027,9328704825,(if q=1 then 20440662255 else 36218066382),0,0⟩,82300,
  ⟨100000000000000,210069833983686,105016661164613,-103806943093156,-13215414021848,5646194865,0,-27818343206674292794⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2879) (b:=2362586814) (c:=2878074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p153
namespace gaph8
def plan:Plan:=⟨3329,2655,1227,398,2,10146,754164770,22176913327,219650347,5936200000000000000,110127746546,10628,68048434⟩
private theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![26945359,172457035872,3120956704,180834100626252735,1416411854519133426720,37548498068971205640,35809078304544,4143851585760],
  ![26924594,172256823195,3117432191,180624162659490104,1414213584279295289355,37491384477095020451,35754610477987,4137613196865],
  (20819402895,67393055169720,20813632635,67365335476650),
  (20819402895,67393055169720,20799482159,67306514009657),
  (20847727786,67510848517200,20813632635,67365335476650),
  (42188139186,169504419229100,42134626560,169217935549125),
  (26874584248,93732098513592,26818287545,93473392628945)⟩
private theorem readData:inputs plan=values:=
 readAll 3329 2655 1227 398 2 10146 values (by decide +kernel)
def q29:Quote:=
 ⟨plan,fun q => ⟨true,765,11175739522,127,159,428006,7869214271,(if q=1 then 19042856641 else 34152197021),0,0⟩,75000,
  ⟨100000000000000,210185143963000,105072932826006,-103744194710422,-13090799014690,12439800951,0,-27841279124581204791⟩⟩
theorem q29_ok:Checked q29:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2655) (b:=2184486830) (c:=2654074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) q29.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end gaph8
namespace gapp196
def plan:Plan:=⟨3634,2860,1355,471,2,11070,700503271,24038957927,236521847,5936200000000000000,142376753725,11448,79761085⟩
private theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![31668596,220563856090,3900988520,231277700121394520,1972606812212839670890,51132003828535803745,48763333281520,5579390365120],
  ![31646087,220327971314,3896898720,231030357290405607,1969788700819097769534,51060009133589159275,48694673713400,5571592477880],
  (26817444565,94318431700865,26810539845,94282532826825),
  (26817444565,94318431700865,26793845369,94207024658937),
  (26850859496,94469625603775,26810539845,94282532826825),
  (54700257875,239611379493985,54636661212,239240098568693),
  (35318542405,134716364556545,35251191987,134377428268413)⟩
private theorem readData:inputs plan=values:=
 readAll 3634 2860 1355 471 2 11070 values (by decide +kernel)
def q29:Quote:=
 ⟨plan,fun q => ⟨true,824,10610258514,145,151,428014,8471740823,(if q=1 then 19079902185 else 33925028385),0,0⟩,75000,
  ⟨100000000000000,210979503600686,105471772838122,-104030276996564,-12924114524833,12011984979,0,-27874289027840491093⟩⟩
theorem q29_ok:Checked q29:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2860) (b:=2414990908) (c:=2859074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) q29.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end gapp196
end Guard77
namespace Cross43
open Guard77
def Win (x:Point):Prop:=
 0 < p111.ticket.row.eval x\/
 0 < p153.ticket.row.eval x\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=75000/\0 < gaph8.q29.row.eval x)\/
 (x.t+4*x.n+2*x.m-2*x.v-235920<=75000/\0 < gapp196.q29.row.eval x)
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2110680,-1055170,1040835,129311,0,0,278738505305⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp111,hp153,hgaph8q29,hgapp196q29⟩:=bad
 by_cases low75000:x.t+4*x.n+2*x.m-2*x.v-235920<=75000
 ·exact Row.reject d.nn
   (Row.combine 4158473753719743105220520275304 (hgapp196q29 low75000)
   (Row.combine 12185031644290175451264386575619 (hgaph8q29 low75000)
   (Row.combine 2854039615209587058728156965396 hp153
   (Row.combine 6867322741739233907084503438850 hp111
   (Row.times 2606486775495873952229756725516900000000 h))))) (by decide +kernel)
 ·have hg:(band 75000).eval x<=0:=by
   dsimp only [band,Row.eval]
   omega
  exact Row.reject d.nn
   (Row.combine 92145688328035437876523000000 hg
   (Row.combine 243054989643515223 hp153
   (Row.combine 203929102119917483 hp111
   (Row.times 44606263488015235162123477 h)))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (room:2372*(n₀+n₁)+2770*tau<=567090294)
 (row:278738505305<=1000000*t+2110680*n₀+1055170*n₁-1040835*n₃-129311*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end Cross43
namespace Cross43
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p111.ticket_ok rfl d hs h
 ·exact b.redeem p153.ticket_ok rfl d hs h
 ·exact b.redeemBand gaph8.q29_ok d hs h.1 h.2
 ·exact b.redeemBand gapp196.q29_ok d hs h.1 h.2
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact dispatch77 ⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩ pass.1 pass.2
theorem pay77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (room:2372*((count f.k 0:ℤ)+(count f.k 1:ℤ))+2770*(d.natDegree:ℤ)<=567090294)
 (row:278738505305<=1000000*((f.WF:ℤ)-5242874)+2110680*(count f.k 0:ℤ)+1055170*(count f.k 1:ℤ)-1040835*(count f.k 3:ℤ)-129311*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht room row)
end Cross43
end ProximityPrize.SubmissionBinaryLower
