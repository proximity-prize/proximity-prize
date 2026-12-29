import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.CrossMu63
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
namespace p125
def plan:Plan:=⟨5347,3081,1425,1047,3,15965,591907842,30229331187,255282071,5936200000000000000,244574552150,18504,176287636⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![49199229,468511955964,4876802700,491269848445836837,5814957129973264238121,89519026191601522670,85372088272240,7513933166740],
  ![49170941,468119649060,4872056420,490858485302131100,5808583893517677960380,89408913830281563210,85267076827240,7504184307620],
  (67605652787,317829396766993,67588786398,317722595333682),
  (67605652787,317829396766993,67560588271,317546478021960),
  (67690306985,318358315713810,67616990686,317898778531138),
  (114060594362,641785820881218,113956898455,641008958459800),
  (100518256931,540800394550674,100388394876,539865928969290)⟩
private theorem readData:inputs plan=values:=
 readAll 5347 3081 1425 1047 3 15965 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,975,10688755045,181,135,428030,10025121756,(if q=1 then 20711779649 else 36412104653),0,0⟩,82300,
  ⟨100000000000000,229364967380472,114670058452012,-109772774918308,-9653109902032,26814611573,0,-28672700750039870236⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3081) (b:=2535817998) (c:=3080074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p125
namespace p169
def plan:Plan:=⟨5111,2931,1363,940,1,15236,624876091,28818753019,241793223,5936200000000000000,211923357623,5864,53268576⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![44667266,405723946532,4198735416,425431921786077756,4804009885117146472314,73532603279276401249,70126230845312,6154298047136],
  ![44640307,405367470427,4194440035,425058129916099210,4798486547605881196070,73437586290220389210,70035615484805,6145904871685],
  (58827973262,264020256068711,58812532256,263927041344345),
  (58827973262,264020256068711,58786870600,263773964082620),
  (58853648072,264173445499373,58786870600,263773964082620),
  (99264793481,533394769256839,99170261173,532718505672732),
  (85549812452,436091163900631,85433137961,435295762302588)⟩
private theorem readData:inputs plan=values:=
 readAll 5111 2931 1363 940 1 15236 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,924,10723177115,172,140,428025,9496513602,(if q=1 then 20217593565 else 35688033872),0,0⟩,82300,
  ⟨100000000000000,229916649028299,114945289414030,-110100807625994,-9622650268473,9505048435,0,-28683514931235596904⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2931) (b:=2429442138) (c:=2930074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p169
namespace p198
def plan:Plan:=⟨5247,3025,1396,2101,2,15656,604150263,29876138607,250101347,5936200000000000000,230494604906,12108,113122024⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![47370254,442450017637,4615728769,463941955608047950,5385931275243768172550,83095673328072424250,79246295018889,6982445411425],
  ![47342499,442072422750,4611153456,463546019115055674,5379914403884822220300,82991547121914447156,79146992422512,6973218529200],
  (63909781353,294876757913067,63893543472,294775829709108),
  (63909781353,294876757913067,63866378169,294609321800970),
  (63964145050,295210074348125,63893543472,294775829709108),
  (107743337471,594804439646263,107643509289,594070649570340),
  (134361297026,803747481630148,134205345865,802498929727140)⟩
private theorem readData:inputs plan=values:=
 readAll 5247 3025 1396 2101 2 15656 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,955,10681931582,179,137,428028,9822100794,(if q=1 then 20501935224 else 36093925611),0,0⟩,82300,
  ⟨100000000000000,229497361367481,114736003871180,-114381638656467,-9664762803618,18200496469,0,-28669795475416336022⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3025) (b:=2485741454) (c:=3024074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p198
namespace p212
def plan:Plan:=⟨5082,2937,1360,1170,2,15166,622139356,28804675639,242858947,5936200000000000000,210964027560,11756,106435892⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![44553063,403260914109,4224569297,422849247596807295,4756468522323058421837,73688237827997368862,70274655731007,6204837772705],
  ![44526150,402906002442,4220256312,422477096157360858,4750987743052959985696,73593093729855548758,70183919149640,6196392947096],
  (58177291315,260154124344686,58162073827,260062390381508),
  (58177291315,260154124344686,58136538757,259910735566526),
  (58228393534,260457716419342,58162073827,260062390381508),
  (98352010235,526664660230766,98258074240,525994888450970),
  (92086359430,481693011258446,91964114461,480837492831454)⟩
private theorem readData:inputs plan=values:=
 readAll 5082 2937 1360 1170 2 15166 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,928,10973198044,168,139,428026,9538264254,(if q=1 then 20509365146 else 36250701682),0,0⟩,82300,
  ⟨100000000000000,229368874337548,114671342055596,-109935840096841,-9686862852070,18681869171,0,-28663108300149957037⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2937) (b:=2421853870) (c:=2936074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p212
end Guard77
namespace uAQf
open Guard77
def Win (x:Point):Prop:=
 0 < p125.ticket.row.eval x\/
 0 < p169.ticket.row.eval x\/
 0 < p198.ticket.row.eval x\/
 0 < p212.ticket.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2294668,-1147192,1103801,96674,0,0,286690184010⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp125,hp169,hp198,hp212⟩:=bad
 exact Row.reject d.nn
  (Row.combine 44045266136061823880508516550384972 hp212
  (Row.combine 8480688859234923212640422465221760 hp198
  (Row.combine 13012755584926751099215073498559144 hp169
  (Row.combine 17674052265221514688924405259959849 hp125
  (Row.times 8321276284544501288128841777412572500000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:286690184010<=1000000*t+2294668*n₀+1147192*n₁-1103801*n₃-96674*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQf
namespace uAQf
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p125.ticket_ok rfl d hs h
 ·exact b.redeem p169.ticket_ok rfl d hs h
 ·exact b.redeem p198.ticket_ok rfl d hs h
 ·exact b.redeem p212.ticket_ok rfl d hs h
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
 (row:286690184010<=1000000*((f.WF:ℤ)-5242874)+2294668*(count f.k 0:ℤ)+1147192*(count f.k 1:ℤ)-1103801*(count f.k 3:ℤ)-96674*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAQf
end ProximityPrize.SubmissionBinaryLower
