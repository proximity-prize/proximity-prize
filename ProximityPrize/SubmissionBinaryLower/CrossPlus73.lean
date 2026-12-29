import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.OuterLoad72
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
namespace p42
def plan:Plan:=⟨5145,2770,1310,1189,1,15409,661036479,28222650683,228542923,5936200000000000000,199574286385,5542,50376780⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![42693405,388051029470,3544239930,406900549106810750,4612954865420467572975,62414166087384922965,59522850964500,4909657883130],
  ![42666917,387703606124,3540403480,406536249729791517,4607579699632041295709,62329900392875387740,59442488849120,4902573239720],
  (57148889615,254020276213495,57132830030,253925927862885),
  (57148889615,254020276213495,57108166940,253779329518500),
  (57173565766,254166984509300,57108166940,253779329518500),
  (94225473120,499246361777025,94134012104,498602046349577),
  (90402253060,471830177217140,90282107019,470990847222415)⟩
private theorem readData:inputs plan=values:=
 readAll 5145 2770 1310 1189 1 15409 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,873,10946879240,165,146,428019,8977267604,(if q=1 then 19922049692 else 35356567988),0,0⟩,82300,
  ⟨100000000000000,231190416856494,115582311141546,-109085339901454,-8991993393529,11163823826,0,-28890892649177169167⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2770) (b:=2336361264) (c:=2769074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p42
namespace p173
def plan:Plan:=⟨5595,2988,1481,1294,2,16781,611579700,30579124095,247056247,5936200000000000000,264201545101,11960,118245537⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![50153007,495724857342,4448447250,519804617371331346,6411267456025694827038,85245451839932257965,81296485047180,6647091744930],
  ![50124275,495315552384,4443983178,519375430492977059,6404383184286607589334,85138937651564478165,81194905091808,6638199314502],
  (73030172814,352293326949541,73011118476,352172104469525),
  (73030172814,352293326949541,72982150929,351985091887697),
  (73088142243,352667677972737,73011118476,352172104469525),
  (122502542400,709221901888367,122393518989,708383069530137),
  (115532711125,654724053091745,115391288003,653651297126973)⟩
private theorem readData:inputs plan=values:=
 readAll 5595 2988 1481 1294 2 16781 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,944,10636207861,184,139,428026,9702791423,(if q=1 then 20336902132 else 35823515454),0,0⟩,82300,
  ⟨100000000000000,231143472524737,115559918381375,-108771985777336,-8906430135478,20924499681,0,-28926509460522797346⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2988) (b:=2644183572) (c:=2987074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p173
namespace p216
def plan:Plan:=⟨5399,2925,1438,1236,2,16201,624670450,29698058367,241871347,5936200000000000000,241815006791,11708,111989954⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![47398951,453264316650,4173005606,475281561522155625,5667683351271572540175,77291426374844595375,73710927238256,6104063415450],
  ![47371051,452879088298,4168727794,474877620767439526,5661411863656032736798,77192523244832079469,73616605761468,6095721682050],
  (66358843275,310007658550350,66341204400,309898558480725),
  (66358843275,310007658550350,66313901999,309728092106477),
  (66413481376,310348897428900,66341204400,309898558480725),
  (111684701778,626389241375872,111582251570,625625326472245),
  (104587232505,572757096445730,104454755922,571786041921963)⟩
private theorem readData:inputs plan=values:=
 readAll 5399 2925 1438 1236 2 16201 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,924,11050430369,172,140,428025,9499579169,(if q=1 then 20547912386 else 36347140408),0,0⟩,82300,
  ⟨100000000000000,230517534124963,115246517820515,-108735049512312,-9030846819466,21064561779,0,-28883255910458846045⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2925) (b:=2566566526) (c:=2924074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p216
end Guard77
namespace uAQi
open Guard77
def Win (x:Point):Prop:=
 0 < p42.ticket.row.eval x\/
 0 < p173.ticket.row.eval x\/
 0 < p216.ticket.row.eval x\/
 0 < flat.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2308008,-1153875,1087569,89769,0,0,289020414745⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp42,hp173,hp216,hflatplane52⟩:=bad
 exact Row.reject d.nn
  (Row.combine 153285900692706801474435132381152000000 hflatplane52
  (Row.combine 29177615706064935191507560908990327677889 hp216
  (Row.combine 22491818832011562257007360522591402284557 hp173
  (Row.combine 1079026101061646438806890451698015789464 hp42
  (Row.times 5274905441945981106256604375601663081722245347104 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:289020414745<=1000000*t+2308008*n₀+1153875*n₁-1087569*n₃-89769*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQi
namespace uAQi
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p42.ticket_ok rfl d hs h
 ·exact b.redeem p173.ticket_ok rfl d hs h
 ·exact b.redeem p216.ticket_ok rfl d hs h
 ·exact (b.gates d hs).elim id (fun e => False.elim ((not_lt_of_ge e.1) h))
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
 (row:289020414745<=1000000*((f.WF:ℤ)-5242874)+2308008*(count f.k 0:ℤ)+1153875*(count f.k 1:ℤ)-1087569*(count f.k 3:ℤ)-89769*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAQi
end ProximityPrize.SubmissionBinaryLower
