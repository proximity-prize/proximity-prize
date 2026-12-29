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
namespace uAC3
theorem Xht:rankKerD 4223 2796=37014041420/\localMoment 4223 2796=0x820737fb4b95:=
 Guard77.readRank (by decide +kernel)
theorem VOO:rankKerD 4223 2795=37004103566/\localMoment 4223 2795=0x81faadbf4385:=
 Guard77.readRank (by decide +kernel)
theorem VRJ:rankKerD 4224 2796=37033756046/\localMoment 4224 2796=0x821e72d4b953:=
 Guard77.readRank (by decide +kernel)
theorem VSO:rankKerD 4222 2795=36984400183/\localMoment 4222 2795=0x81e377d6cb05:=
 Guard77.readRank (by decide +kernel)
theorem VGP:rankKerD 5423 2796=64695196820/\localMoment 5423 2796=299898333324117:=
 Guard77.readRank (by decide +kernel)
theorem VYi:rankKerD 5421 2795=64624218191/\localMoment 5421 2795=299459618792425:=
 Guard77.readRank (by decide +kernel)
theorem XbG:rankKerD 5630 2796=70284673955/\localMoment 5630 2796=335263541587365:=
 Guard77.readRank (by decide +kernel)
theorem VPI:rankKerD 5627 2795=70182112508/\localMoment 5627 2795=334609537142437:=
 Guard77.readRank (by decide +kernel)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (17505710839:ℤ)-2400*(n₀+n₁)+(414)*n₃-2398*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2796:ℤ)*(T+1)-q*(localMoment m 2796) -
  ((rankKerD (m-k) 2795:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2795))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=634215768*q
 (W+1)*((T+1)*34626263-q*262752738662-h*3644962994) -
  (T+1)*0x3d2d441644b612a+q*0x8bc410cecda037157e+h*0x2daddf66f63d9851d -
  tau*((T+1)*3644962994-q*50224855846124-h*5096569017410)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=634215768*q
 (W-WF+2)*((T-H+1)*34602699-q*262487422392-h*3641054186) -
  (T-H+1)*0x3d1d73afc3a5ac3+q*0x8b943970ba51e05cce+h*0x2d9d8477abb57e405 -
  tau*((T-H+1)*3641054186-q*50154610660352-h*5089283000230)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=634215768*q
 n₀*localCost q T H 4223 0 +
 n₁*localCost q T H 4223 1 +
 nₑ*localCost q T H 4224 2 +
 nᵣ*localCost q T H 5423 2 +
 n₃*localCost q T H 5630 3 +
 nᵣ*((feeRows 5423 2796 1200 12381)*((T:ℤ)+2796*H+1)-137765760200*q) +
 nₑ*(5594*((T:ℤ)+1)+42452866*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(12381+2796)+2796*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(12381+2796-5)+2795*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
def plan:Plan:=⟨4223,2796,1200,1407,1,12381,634215768,25663010839,230682723,5936200000000000000,137765760200,5594,42452866⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem ufc:affineMoments 1048575 2796 12381 15178=![34626263,262752738662,3644962994,275515904543645994,2578225445659240502654,52664520575817450781,50224855846124,5096569017410]:=
 Guard77.readMoments 2796 12381 4792 1398 _ (by decide +kernel)
private theorem ufa:affineMoments 1048575 2795 12377 15173=![34602699,262487422392,3641054186,275237700586068675,2574778118182453402830,52590863241073648645,50154610660352,5089283000230]:=
 Guard77.readMoments 2795 12377 4791 1397 _ (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=⟨true,910,9124568542,180,143,428022,9357017696,(if q=1 then 18479489086 else 32281566848),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2) :
 uhe.allowance plan.b (plan.J+4*plan.s) plan.W plan.D q ((plan.T+plan.s*42)*q)
  (plan.cap*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem toPlan (q:ℕ) (t n m v e z:ℤ) (pass:udx q t n m v e z):plan.Pass q t n m v e z:=by
 have hw:plan.affineWeight n m v e=affineWeight n m v e:=by
  dsimp only [Plan.affineWeight,plan,affineWeight]
  ring
 have eq (H h:ℕ):plan.rawMargin q H h t n m v e z=rawMargin q H h t n m v e z:=by
  unfold Plan.rawMargin rawMargin
  rw [hw]
  have src : ∀ w,plan.sourcePart q h w z=sourcePart q h w z:=by
   intro w
   unfold Plan.sourcePart
   change Plan.part (affineMoments 1048575 2796 12381 15178) q h (w+1) z _=_
   rw [ufc]
   norm_num [Plan.part,sourcePart,plan] <;> ring
  have cof : ∀ w wf,plan.cofactorPart q H h w wf z=cofactorPart q H h w wf z:=by
   intro w wf
   unfold Plan.cofactorPart
   change Plan.part (affineMoments 1048575 2795 12377 15173) q h (w-wf+2) z _=_
   rw [ufa]
   norm_num [Plan.part,cofactorPart,plan] <;> ring
  dsimp only
  rw [src,cof]
  rfl
 unfold Plan.Pass Plan.Width
 rw [hw,eq,eq,eq]
 exact ⟨⟨pass.1,pass.2.1⟩,pass.2.2⟩
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap
  (toPlan _ _ _ _ _ _ _ pass)
end uAC3
namespace Guard77
namespace p181
def plan:Plan:=⟨4419,2931,1346,829,1,13271,624885661,26753783819,241793223,5936200000000000000,177689234857,5864,47507196⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![38906868,315174809292,4198733950,330484368645068904,3305236355281076226444,64881294510333613195,61875692000740,6154293750290],
  ![38881874,314875134462,4194438570,330170137166265050,3301081346617887714370,64795127961655785785,61793517085960,6145900577770],
  (42466823156,171735832195799,42455949350,171674098759605),
  (42466823156,171735832195799,42434343506,171559669330428),
  (42488440770,171850352491385,42434343506,171559669330428),
  (76871231255,377550072295635,76791609926,377028672309493),
  (62400041940,285570555737717,62304206905,284985991158275)⟩
private theorem readData:inputs plan=values:=
 readAll 4419 2931 1346 829 1 13271 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,924,10975848291,156,138,428027,9496461362,(if q=1 then 20470212501 else 36193293925),0,0⟩,82300,
  ⟨100000000000000,222242676715940,111106362231027,-108201775823250,-11047786358233,7903531497,0,-28293128456385078116⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2931) (b:=2397983366) (c:=2930074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p181
namespace p222
def plan:Plan:=⟨4448,2961,1361,234,1,13361,618579680,26864635619,244262223,5936200000000000000,182606084525,5924,48348726⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![39571563,322933631082,4328963000,338620073636000349,3411088789204912910469,67370290372008640140,64249386057280,6410111414280],
  ![39546359,322629081642,4324579240,338300730764033750,3406834629078416468940,67281661390267859620,64164862780720,6401457872040],
  (43426792800,176966225163092,43415791896,176903221364428),
  (43426792800,176966225163092,43393837568,176786098086372),
  (43448758986,177083440695629,43393837568,176786098086372),
  (78804389986,390238348210109,78723438168,389703854157892),
  (48728347227,205856365827308,48645900780,205394457822420)⟩
private theorem readData:inputs plan=values:=
 readAll 4448 2961 1361 234 1 13361 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,933,10951140737,157,137,428028,9593215857,(if q=1 then 20542259442 else 36289010771),0,0⟩,82300,
  ⟨100000000000000,222032955980446,111001605621840,-109467144114765,-11085660512119,7788458818,0,-28283764551574221219⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2961) (b:=2424810086) (c:=2960074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p222
namespace p152
def plan:Plan:=⟨4500,2968,1359,1935,3,13501,614261431,27374842619,245982171,5936200000000000000,184903123245,17826,146859529⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![40080687,330034395242,4359732300,346065756521159126,3518937554504771273928,68505154447298454270,65331677897640,6470932115340],
  ![40055315,329725337564,4355327788,345741686424123639,3514582229384875392464,68415394670634290230,65246076209888,6462217055252],
  (44656031294,183587301604126,44644729766,183522185124110),
  (44656031294,183587301604126,44622425294,183402023678582),
  (44722998428,183948228068110,44667040173,183642399984638),
  (80462506670,401287353070870,80380425075,400741556182326),
  (98947332494,530600338506646,98819264600,529681359927426)⟩
private theorem readData:inputs plan=values:=
 readAll 4500 2968 1359 1935 3 13501 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,940,10682789988,164,137,428028,9660633811,(if q=1 then 20341326647 else 35853437178),0,0⟩,82300,
  ⟨100000000000000,222708300757162,111339433552366,-115183671925081,-10996617469478,23021320279,0,-28306983588668410633⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2968) (b:=2417190784) (c:=2967074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p152
end Guard77
namespace uAC3
open Guard77
def Win (x:Point):Prop:=
 0 < p181.ticket.row.eval x\/
 0 < p222.ticket.row.eval x\/
 0 < p152.ticket.row.eval x
def udx77 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice_proj:Row:=⟨-1000000,-2221727,-1110712,1106960,110208,0,0,282986201377⟩
private theorem select77_proj (x:Point) (d:Domain x) (hr:cubicRoom.eval x<=0)
 (h:invoice_proj.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp181,hp222,hp152⟩:=bad
 exact Row.reject d.nn
  (Row.combine 130049160614322 hp222
  (Row.combine 117918687866406 hp181
  (Row.combine 4154953902438895682471 hr
  (Row.times 24796784848072800000000 h)))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (room:2388*(n₀+n₁)+2796*tau<=620832000)
 (row:282986201377<=1000000*t+2221727*n₀+1110712*n₁-1106960*n₃-110208*tau):
 udx77 q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77_proj _ d ?_ ?_⟩
 ·dsimp only [cubicRoom,Row.eval]
  omega
 ·dsimp only [invoice_proj,Row.eval]
  omega
private def invoice:Row:=⟨-1000000,-2221727,-1110712,1106960,110208,-94,0,282986435911⟩
private theorem select77 (x:Point) (d:Domain x) (hr:cubicRoom.eval x<=0)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp181,hp222,hp152⟩:=bad
 exact Row.reject d.nn
  (Row.combine 1424371417037581099795731 hp222
  (Row.combine 223033148598530927261709 hp181
  (Row.combine 193020590160838586409411 hp152
  (Row.combine 33525245239520092094921168766889 hr
  (Row.times 184042515579695061346685100000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (room:2388*(n₀+n₁)+2796*tau<=620832000)
 (row:282986435911<=1000000*t+2221727*n₀+1110712*n₁-1106960*n₃-110208*tau+94*E):
 udx77 q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_ ?_⟩
 ·dsimp only [cubicRoom,Row.eval]
  omega
 ·dsimp only [invoice,Row.eval]
  omega
end uAC3
namespace uAC3
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h
 ·exact b.redeem p181.ticket_ok rfl d hs h
 ·exact b.redeem p222.ticket_ok rfl d hs h
 ·exact b.redeem p152.ticket_ok rfl d hs h
theorem ugZ77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx77 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact dispatch77 ⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩ pass.1 pass.2
theorem pay77_proj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (room:2388*((count f.k 0:ℤ)+(count f.k 1:ℤ))+2796*(d.natDegree:ℤ)<=620832000)
 (row:282986201377<=1000000*((f.WF:ℤ)-5242874)+2221727*(count f.k 0:ℤ)+1110712*(count f.k 1:ℤ)-1106960*(count f.k 3:ℤ)-110208*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ77 hq f window kcap hi n3 d red S P Az native gap
  (cross_pass_proj q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht room row)
theorem pay77_full {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (room:2388*((count f.k 0:ℤ)+(count f.k 1:ℤ))+2796*(d.natDegree:ℤ)<=620832000)
 (row:282986435911<=1000000*((f.WF:ℤ)-5242874)+2221727*(count f.k 0:ℤ)+1110712*(count f.k 1:ℤ)-1106960*(count f.k 3:ℤ)-110208*(d.natDegree:ℤ)+94*(exceptionalCount f:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ77 hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht room row)
end uAC3
end ProximityPrize.SubmissionBinaryLower
section UnitNativePlaceNonflatRatioCost6407
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucB
open ucP ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
local notation "I" =>BinaryIRSProfile.Index
theorem uCZi {D:ubN} (q d e:K[X]) (m:ℕ)
 (d_ne:d≠0) (e_ne:e≠0) (coprime:IsCoprime d e)
 (odd_ne:rationalOdd (udN D)≠0)
 (qform:planeMap q=(rationalOdd (udN D)/(planeMap e)^m)*(planeMap d)^m):
 let f₁:=rationalOdd (udN D)/(planeMap e)^m
 ∃ P:K[X],P≠0/\f₁=planeMap P/planeMap Ndom/\
  (∀ i:I,2<=D.k i->P.eval (BinaryIRSProfile.domain i)=0)/\
  -((D.n0+D.n1:ℕ):ℤ)<=spatialDegree f₁:=by
 dsimp only
 let f₁:=rationalOdd (udN D)/(planeMap e)^m
 let L:=D.gj 2*D.gj 1
 have Mdeg:=udu
 have Mn:Ndom≠0:=fun z=>by rw[z,natDegree_zero] at Mdeg;omega
 have nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mne:=nz _ Mn
 have ene:=nz _ e_ne
 obtain ⟨O,On,Oder,Oform⟩:=uBCd L Ndom Mn
  (rationalOdd (udN D)) odd_ne rfl
 have qFact:=qform
 change planeMap q=f₁*(planeMap d)^m at qFact
 have f₁form:f₁=planeMap O/(planeMap Ndom*(planeMap e)^m):=by
  unfold f₁
  rw[Oform,div_div]
 have clear:O*d^m=q*Ndom*e^m:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[f₁form] at qFact
  field_simp at qFact
  linear_combination -qFact
 have divides:e^m∣O*d^m:=by
  rw[clear]
  exact dvd_mul_left _ _
 have cop:IsCoprime (e^m) (d^m):=coprime.symm.pow_left.pow_right
 obtain ⟨P,fac⟩:=cop.dvd_of_dvd_mul_right divides
 have Pn:P≠0:=fun z=>On (by rw[fac,z,mul_zero])
 have Pf:f₁=planeMap P/planeMap Ndom:=by
  rw[f₁form,fac,map_mul,map_pow]
  field_simp
 have Pq:P*d^m=q*Ndom:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[Pf] at qFact
  field_simp at qFact
  linear_combination -qFact
 have highAt (i:I) (hi:2<=D.k i):P.eval (BinaryIRSProfile.domain i)=0:=by
  let x:=BinaryIRSProfile.domain i
  have lx:L.eval x=0:=by unfold L;rw[eval_mul,upT i hi,mul_zero]
  have mx:Ndom.eval x=0:=ujw i
  have ox:=congrArg (eval x) Oder
  rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,lx,mx,zero_mul,mul_zero,add_zero] at ox
  have h:O.eval x=0:=sq_eq_zero_iff.mp ox.symm
  by_cases en:e.eval x=0
  ·have dn:d.eval x≠0:=by
    rintro dz
    obtain ⟨U,V,bez⟩:=coprime
    have q:=congrArg (eval x) bez
    rw[eval_add,eval_mul,eval_mul,eval_one,en,dz,mul_zero,mul_zero,add_zero] at q
    exact zero_ne_one q
   have e:=congrArg (eval x) Pq
   rw[eval_mul,eval_mul,eval_pow,mx,mul_zero] at e
   exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m dn)
  ·have e:=congrArg (eval x) fac
   rw[eval_mul,eval_pow,h] at e
   exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m en)
 let high:=ugY D
 have roots (i:I) (hi:i∈high):(X-C (BinaryIRSProfile.domain i))^1∣P:=by
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (highAt i (Finset.mem_filter.mp hi).2)
 have count:=utE high BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  P Pn (fun _=>1) roots
 have degCount:D.n2+D.n3<=P.natDegree:=by
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,uk0] using count
 refine ⟨P,Pn,Pf,highAt,?_⟩
 change -((D.n0+D.n1:ℕ):ℤ)<=spatialDegree f₁
 rw[Pf,ufz (nz _ Pn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,Mdeg]
 have eq:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at eq
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN ucP
open ucB udk ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 2000000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
structure wv7 {D:ubN} (S:ubh D) (q:K[X]) where
 num:K[X]
 den:K[X]
 auxiliary:K[X]
 qmN:num≠0
 den_ne:den≠0
 auxiliary_ne:auxiliary≠0
 numerator_denominator_coprime:IsCoprime num den
 derivative_ne:(num*den).derivative≠0
 wronskian_form:planeMap q=(planeMap auxiliary/planeMap Ndom)*(planeMap num)^2
 auxiliary_high_roots: ∀ i:I,2<=D.k i->auxiliary.eval (BinaryIRSProfile.domain i)=0
 auxiliary_three: ∀ i:I,3<=D.k i->2<=auxiliary.rootMultiplicity (BinaryIRSProfile.domain i)
 auxiliary_degree:spatialDegree (planeMap auxiliary/planeMap Ndom)=
  spatialDegree (rationalOdd (udN D))-2*(den.natDegree:ℤ)
 derivative_degree:2*((num*den).derivative.natDegree:ℤ)+
  spatialDegree (rationalOdd (udN D))<=4*(den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)
 odd_degree:spatialDegree (rationalOdd (udN D))<=(D.W_F:ℤ)-5242874
 plane_excess:5*max 0 (spatialDegree (planeValue S)-1048575)<=
  2*((D.W_F:ℤ)-5242874-spatialDegree (rationalOdd (udN D)))
theorem uCaK {D:ubN} (S:ubh D) (p0:S.P0=0)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
 (q r:K[X]) (qn:q≠0)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (O_ne:rationalOdd (udN D)≠0)
 (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (udN D))
 (nonflat:rationalDerivative ratioRoot≠0):Nonempty (wv7 S q):=by
 let f:=udN D
 let O:=rationalOdd f
 let φ:=spatialDegree O
 let t:ℤ:=D.W_F-5242874
 let ell:ℤ:=D.n0+D.n1
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have nz (p:K[X]) (pn:p≠0):planeMap p≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:Ndom≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have Mne:=nz _ Mn
 have abn:a*b≠0:=mul_ne_zero D.ucc bn
 have fne:f≠0:=div_ne_zero (nz _ abn) Mne
 have qne:=nz _ qn
 have lamCoeffNe:=ue4.2.1
 let lam:=planeMap (C (Ndom.coeff 1))
 have lamNe:=nz _ (C_ne_zero.mpr lamCoeffNe)
 have lamDegree:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qSq:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=by
  have eq:planeMap (a*b)=planeMap Ndom*f:=by
   unfold f udN a b
   field_simp
  rw[<-map_pow,q2,<-ufU]
  change rationalDerivative (planeMap (a*b))=_
  rw[eq,ugO,ufU,ue4.1]
  rfl
 have fw:spatialDegree f<=2*t-2:=by
  have la:=D.uh3 2
  have lb:=D.uh3 1
  have lo:=D.hWF_lo
  change a.natDegree<=D.W_F+1-5242875 at la
  change b.natDegree<=D.W_F+1-3145725 at lb
  change 5242875<=D.W_F+1 at lo
  have productDegree:(a*b).natDegree=a.natDegree+b.natDegree:=natDegree_mul D.ucc bn
  change spatialDegree (planeMap (a*b)/planeMap Ndom)<=_
  rw[ufz (nz _ abn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,
   udu,productDegree]
  dsimp only[t];omega
 have lower: -ell<=φ:=by
  let high:=(ugY D).map BinaryIRSProfile.domain
  have hw (x:K) (hx:x∈high):(a*b).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   unfold b
   rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have hM (x:K) (hx:x∈high):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact ujw i
  have n:=uAcv (a*b) Ndom Mn O O_ne rfl high hw hM
  simp only[high,Finset.card_map,uk0,udu] at n
  change (((D.n2+D.n3):ℕ):ℤ)<=(2097152:ℤ)+φ at n
  have partition:=D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at partition
  dsimp only[ell]
  omega
 have qDegree:(q.natDegree:ℤ)=1048576+φ:=by
  have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
   rw[uc8 lamNe fne,lamDegree,zero_add,uc8 Mne (pow_ne_zero 2 O_ne),
    spatialDegree_algebraMap,udu,udA O_ne,Nat.cast_ofNat]
   change D.W_F+1-5242875+2*(D.n0+D.n1)<527182 at width
   have lo:=D.hWF_lo
   change 5242875<=D.W_F+1 at lo
   dsimp only[ell,t] at lower fw
   change spatialDegree f<2097152+2*φ
   omega
  have e:=(usV (mul_ne_zero lamNe fne) (mul_ne_zero Mne (pow_ne_zero 2 O_ne)) dom).2
  rw[<-qSq,udA qne,spatialDegree_algebraMap,
   uc8 Mne (pow_ne_zero 2 O_ne),udA O_ne,spatialDegree_algebraMap,udu] at e
  change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*φ at e
  omega
 obtain ⟨d,e,en,cop,re⟩:=uASm ratioRoot
 have dne:d≠0:=by
  intro z
  have r:=ratio
  rw[re,z,map_zero,zero_div,zero_pow (by decide)] at r
  exact div_ne_zero qne O_ne r.symm
 have diff:(d*e).derivative≠0:=fun h=>nonflat (re.symm ▸ (uBVG en).mpr h)
 let O₀:=O/(planeMap e)^2
 have O₀n:O₀≠0:=div_ne_zero O_ne (pow_ne_zero 2 (nz _ en))
 have qform:planeMap q=O₀*(planeMap d)^2:=by
  rw[re,div_pow] at ratio
  have h:=(div_eq_iff O_ne).mp ratio.symm
  unfold O₀
  rw[h]
  ring
 obtain ⟨A,An,Af,highRoots,_⟩:=uCZi q d e 2 dne en cop O_ne qform
 let Y₀:=Ndom*e^4+d^4
 have Yd:Y₀.derivative=C (Ndom.coeff 1)*e^4:=by
  unfold Y₀
  rw[derivative_add,derivative_mul,ufG,ufG,ue4.1,mul_zero,add_zero,add_zero]
 have Yn:Y₀≠0:=fun z=>by
  rw[z,derivative_zero] at Yd
  exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero 4 en) Yd.symm
 have yf:lam*f=O₀^2*planeMap Y₀:=by
  have e₀:O₀^2*(planeMap e)^4=O^2:=by
   unfold O₀
   field_simp[nz _ en]
  rw[qform,mul_pow] at qSq
  simp only[Y₀,map_add,map_mul,map_pow]
  linear_combination -qSq+planeMap Ndom*e₀-
   CharTwo.two_eq_zero (R:=E)*planeMap Ndom*O₀^2*(planeMap e)^4
 have O₀deg:spatialDegree O₀=φ-2*(e.natDegree:ℤ):=by
  unfold O₀
  rw[ufz O_ne (pow_ne_zero 2 (nz _ en)),udA (nz _ en),spatialDegree_algebraMap]
  simp only[φ,O,f,Nat.cast_ofNat]
 have ye:=congrArg spatialDegree yf
 rw[uc8 lamNe fne,lamDegree,zero_add,uc8 (pow_ne_zero 2 O₀n) (nz _ Yn),
  udA O₀n,O₀deg,spatialDegree_algebraMap,Nat.cast_ofNat] at ye
 have Ylow:4*e.natDegree+1<=Y₀.natDegree:=by
  have d:Y₀.derivative≠0:=by rw[Yd];exact mul_ne_zero (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en)
  have ld:Y₀.natDegree≠0:=fun z=>d (derivative_of_natDegree_zero z)
  have h:=natDegree_derivative_lt ld
  rw[Yd,natDegree_mul (C_ne_zero.mpr lamCoeffNe) (pow_ne_zero _ en),natDegree_C,natDegree_pow,zero_add] at h
  omega
 have phiUpper:φ<=t:=by omega
 obtain ⟨low,high,low0,low4,hd,split⟩:=usP 2 (by decide)
 have dCap:=uASE 2 Ndom low high d e Y₀ ⟨low0,low4⟩ en hd split rfl
 change (d*e).derivative.natDegree<=e.natDegree+Y₀.natDegree/4 at dCap
 have degBound:2*((d*e).derivative.natDegree:ℤ)+φ<=4*(e.natDegree:ℤ)+t:=by omega
 have planeBound:5*max 0 (spatialDegree (planeValue S)-1048575)<=2*(t-φ):=by
  by_cases z:planeValue S=0
  ·simp[z,spatialDegree]
   omega
  have Rn:planeMap r≠0:=by
   have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
    (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
   rw[centre]
   exact mul_ne_zero qne (pow_ne_zero 2 z)
  have e:=uy7 S 1 0
  rw[<-r2,map_pow] at e
  let product:=b*((D.Pj 0).comp (X^2))+c*((D.Pj 1).comp (X^2))
  change (planeMap r)^2*planeValue S=planeMap product at e
  have Edeg:=congrArg spatialDegree e
  have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne
   (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
  rw[uc8 (pow_ne_zero 2 Rn) z,udA Rn,centre,
   uc8 qne (pow_ne_zero 2 z),udA z,spatialDegree_algebraMap,
   spatialDegree_algebraMap,qDegree] at Edeg
  have pb:=D.ulA 1
  have pc:=D.ulA 0
  have lb:=D.uh3 1
  have lc:=D.uh3 0
  change 2*(D.Pj 1).natDegree<=D.W_F-2097150 at pb
  change 2*(D.Pj 0).natDegree<=D.W_F at pc
  change b.natDegree<=D.W_F+1-3145725 at lb
  change c.natDegree<=D.W_F+1-1048575 at lc
  have dProduct:(product.natDegree:ℤ)<=7340024+2*t:=by
   unfold product
   have le:=natDegree_add_le (b*(D.Pj 0).comp (X^2)) (c*(D.Pj 1).comp (X^2))
   have left:=natDegree_mul_le (p:=b) (q:=(D.Pj 0).comp (X^2))
   have right:=natDegree_mul_le (p:=c) (q:=(D.Pj 1).comp (X^2))
   rw[ujX] at left right
   have low:=D.hWF_lo
   change 5242875<=D.W_F+1 at low
   dsimp only[t]
   omega
  norm_num only [Nat.cast_ofNat] at Edeg
  omega
 have triple (i:I) (hi:3<=D.k i):2<=A.rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  have mid:3<=b.rootMultiplicity x:=by
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=b.rootMultiplicity x at h
   omega
  have mx:Ndom.eval x=0:=ujw i
  have lo:0<Ndom.rootMultiplicity x:=(rootMultiplicity_pos Mn).mpr mx
  have yl:Y₀.rootMultiplicity x<=1:=by
   by_cases hy:Y₀.eval x=0
   ·have dx:d.eval x=0:=by
     simp only[Y₀,eval_add,eval_mul,eval_pow,mx,zero_mul,zero_add] at hy
     exact eq_zero_of_pow_eq_zero hy
    have ex:e.eval x≠0:=by
     intro ex
     obtain ⟨B,G,bez⟩:=cop
     have h:=congrArg (eval x) bez
     rw[eval_add,eval_mul,eval_mul,eval_one,dx,ex,mul_zero,mul_zero,add_zero] at h
     exact zero_ne_one h
    have nd:Y₀.derivative.eval x≠0:=by
     rw[Yd,eval_mul,eval_C,eval_pow]
     exact mul_ne_zero lamCoeffNe (pow_ne_zero _ ex)
    have nn:Y₀.derivative≠0:=fun h=>nd (by rw[h,eval_zero])
    have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Y₀ x nn
    rw[rootMultiplicity_eq_zero nd] at h
    omega
   ·rw[rootMultiplicity_eq_zero hy];omega
  have relation:C (Ndom.coeff 1)*(a*b)*Ndom=A^2*Y₀:=by
   apply IsFractionRing.injective K[X] E
   change lam*(planeMap (a*b)/planeMap Ndom)=O₀^2*planeMap Y₀ at yf
   change planeMap (C (Ndom.coeff 1)*(a*b)*Ndom)=planeMap (A^2*Y₀)
   change O₀=planeMap A/planeMap Ndom at Af
   rw[Af] at yf
   unfold lam at yf
   simp only [map_mul,map_pow] at yf ⊢
   field_simp [Mne] at yf
   linear_combination yf
  have eq:=congrArg (rootMultiplicity x) relation
  rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn) Mn),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr lamCoeffNe) abn),rootMultiplicity_mul abn,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 An) Yn),pow_two,
   rootMultiplicity_mul (mul_ne_zero An An)] at eq
  change 2<=A.rootMultiplicity x
  omega
 exact ⟨⟨d,e,A,dne,en,An,cop,diff,by rw[qform,<-Af],highRoots,triple,by rw[<-Af];exact O₀deg,
  degBound,phiUpper,planeBound⟩⟩
end
section
open Polynomial ubY ubY.ubN ucP ujA
open ucB ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "Lx" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "J" =>(algebraMap L[X] Lx)
local notation (priority:=high) "X" =>Polynomial.X
private theorem uAuR {F:Type*} [Field F] {a b:F[X]}
 (cop:IsCoprime a b) {x:F} (hb:b.eval x=0):a.eval x≠0:=by
 intro ha
 obtain ⟨u,v,h⟩:=cop
 have e:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,ha,hb,mul_zero,mul_zero,add_zero] at e
 exact zero_ne_one e
private theorem uA8O (i:I):Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have mn:Ndom≠0:=fun z=>dn (by rw[z,derivative_zero])
 have p:=(rootMultiplicity_pos mn).mpr (ujw i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 omega
noncomputable def u4v (D:ubN) (n d:K[X]):Finset I:=
 (ugY D).filter fun i=>n.eval (BinaryIRSProfile.domain i)≠D.y i*d.eval (BinaryIRSProfile.domain i)
private theorem uAzt {D:ubN} (S:ubh D) (p q r n d:K[X])
 (bn:D.gj 1≠0) (qn:q≠0) (dn:d≠0) (vRep:planeValue S=planeMap n/planeMap d)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative) (centre:planeMap r=planeMap q*(planeValue S)^2)
 (i:I) (hi:2<=D.k i) (small:D.k i<=4) (miss:i∈u4v D n d):
 5*((d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)+1)+4*((D.k i:ℤ)-2)<=
  2*(q.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 let x:=BinaryIRSProfile.domain i
 let v:=planeValue S
 let B:=D.gj 1
 let n₀:=n+d*C (D.y i)
 have nz (P:K[X]) (Pn:P≠0):planeMap P≠0:=fun z=>Pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mismatch:=(Finset.mem_filter.mp miss).2
 have nEval:n₀.eval x≠0:=by
  intro z
  unfold n₀ at z
  rw[eval_add,eval_mul,eval_C] at z
  exact mismatch ((eq_neg_of_add_eq_zero_left z).trans (by rw[CharTwo.neg_eq,mul_comm]))
 have n₀n:n₀≠0:=fun z=>nEval (by simp[z])
 let V₀:=v+planeMap (C (D.y i))
 have V₀f:V₀=planeMap n₀/planeMap d:=by
  unfold V₀ v n₀
  rw[vRep,map_add,map_mul]
  have:=nz _ dn
  field_simp<;>ring
 have V₀n:V₀≠0:=V₀f.symm ▸ div_ne_zero (nz _ n₀n) (nz _ dn)
 have V₀ord:ord x V₀=-(d.rootMultiplicity x:ℤ):=by
  rw[V₀f,uo4 _ n₀n dn,rootMultiplicity_eq_zero nEval,Nat.cast_zero,zero_sub]
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let h:=D.f1.eval y
 let R:=r+q*y^2
 have unshifted:planeMap R=planeMap q*V₀^2:=by
  simp only[R,V₀,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[centre]
  dsimp only[v,y]
  ring
 have rn:R≠0:=fun e=>mul_ne_zero (nz _ qn) (pow_ne_zero 2 V₀n) (by rw[<-unshifted,e,map_zero])
 have rSq:R^2=(B*h).derivative:=(urZ p q r y p2 q2 r2).2
 have hn:h≠0:=fun z=>pow_ne_zero 2 rn (by rw[rSq,z,mul_zero,derivative_zero])
 have δn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have Vq:V₀=planeMap U/planeMap δ:=by
  have:=nz _ δn
  unfold V₀ U v planeValue y
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap (C (D.y i))=_
  field_simp<;>ring
 have un:U≠0:=fun z=>V₀n (by rw[Vq,z,map_zero,zero_div])
 have jets:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨hc,hb,_⟩:=u0q S i small y derivative_C jets
 have cr:=uw6 x B h U δ R (2*D.k i-2) (2*D.k i) un δn rn rSq hb hc
 change min ((B.rootMultiplicity x:ℤ)+((2*D.k i:ℕ):ℤ))
  ((h.rootMultiplicity x:ℤ)+((2*D.k i-2:ℕ):ℤ))<=
   2*(R.rootMultiplicity x:ℤ)+ord x (planeMap U/planeMap δ) at cr
 rw[<-Vq,V₀ord] at cr
 have cOrder:=(le_rootMultiplicity_iff hn).mpr (uAGh i small y jets)
 have bOrder:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*D.k i-1<=h.rootMultiplicity x at cOrder
 change 2*D.k i-3<=B.rootMultiplicity x at bOrder
 have ro:=congrArg (ord x) unshifted
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 V₀n),ord_pow _ V₀n,ord_algebraMap,V₀ord] at ro
 change 5*((d.rootMultiplicity x:ℤ)+1)+4*((D.k i:ℤ)-2)<=2*(q.rootMultiplicity x:ℤ)
 omega
private theorem qOJ {D:ubN} (S:ubh D) (q r n d:K[X])
 (qn:q≠0) (dn:d≠0) (cop:IsCoprime n d)
 (vRep:planeValue S=planeMap n/planeMap d) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (centre:planeMap r=planeMap q*(planeValue S)^2) (x:L):
 5*((d.map jK).rootMultiplicity x:ℤ)<=2*((q.map jK).rootMultiplicity x:ℤ):=by
 let d₀:=d.map jK
 let n₀:=n.map jK
 let q₀:=q.map jK
 let r₀:=r.map jK
 let v:=extend jK (planeValue S)
 change 5*(d₀.rootMultiplicity x:ℤ)<=2*(q₀.rootMultiplicity x:ℤ)
 by_cases h:d₀.rootMultiplicity x=0
 ·rw[h];omega
 have dm:d₀≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dn
 have dRoot:=(rootMultiplicity_pos dm).mp (Nat.pos_of_ne_zero h)
 have nEval:n₀.eval x≠0:=uAuR (cop.map (mapRingHom jK)) dRoot
 have nm:n₀≠0:=fun z=>nEval (by simp[z])
 have nz (p:L[X]) (pn:p≠0):J p≠0:=fun z=>pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have vForm:v=J n₀/J d₀:=by
  simpa only [v,n₀,d₀,map_div₀,extend_algebraMap] using congrArg (extend jK) vRep
 have vn:v≠0:=vForm.symm ▸ div_ne_zero (nz _ nm) (nz _ dm)
 have vOrd:ord x v=-(d₀.rootMultiplicity x:ℤ):=by
  rw[vForm,uo4 _ nm dm,rootMultiplicity_eq_zero nEval,Nat.cast_zero,zero_sub]
 have rForm:J r₀=J q₀*v^2:=by
  simpa only [r₀,q₀,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) centre
 have qNe:J q₀≠0:=nz _ ((Polynomial.map_ne_zero_iff (jK).injective).mpr qn)
 have rNe:J r₀≠0:=rForm ▸ mul_ne_zero qNe (pow_ne_zero 2 vn)
 have e:=uy7 S 1 0
 rw[<-r2,map_pow] at e
 have eq:=congrArg (extend jK) e
 simp only[map_mul,map_pow,extend_algebraMap] at eq
 have ordEq:=congrArg (ord x) eq
 change ord x ((J r₀)^2*v)=ord x (J _) at ordEq
 rw[ord_mul _ (pow_ne_zero 2 rNe) vn,ord_pow _ rNe,rForm,ord_mul _ qNe (pow_ne_zero 2 vn),
  ord_pow _ vn,ord_algebraMap,ord_algebraMap,vOrd] at ordEq
 omega
private theorem uBl3 (cost theta aux tau der:ℤ) (tau0:0<=tau) (der0:0<=der)
 (qForm:theta=aux+2*tau) (costBound:5*cost<=2*theta) (contact:0< tau->tau-1<=der):
 cost<=max 0 aux+der:=by
 by_cases h:0< tau
 ·have:=contact h
  omega
 ·omega
theorem uCaJ {D:ubN} (S:ubh D) (dataq:K[X])
 (data:wv7 S dataq) (bn:D.gj 1≠0) (qn:dataq≠0)
 (p r n d:K[X]) (dn:d≠0) (cop:IsCoprime n d) (vRep:planeValue S=planeMap n/planeMap d)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:dataq^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative) (centre:planeMap r=planeMap dataq*(planeValue S)^2)
 (small: ∀ i,D.k i<=3):
 ((d.natDegree+(u4v D n d).card+D.n3:ℕ):ℤ)+max 0 (spatialDegree (planeValue S)-1048575)<=
  (D.W_F:ℤ)-5242874+((D.n0+D.n1:ℕ):ℤ):=by
 let lift:=uh4
 let miss:=(u4v D n d).map lift
 let d₀:=d.map jK
 let q₀:=dataq.map jK
 let P₀:=data.num.map jK
 let Q₀:=data.den.map jK
 let A₀:=data.auxiliary.map jK
 let M₀:=Ndom.map jK
 let aux:=J A₀/J M₀
 let diff:=(P₀*Q₀).derivative
 let triple:=(Finset.univ.filter fun i:I=>D.k i=3).map lift
 let sites:=d₀.roots.toFinset∪(miss∪triple)
 let low:=((Finset.univ:Finset I)\ugY D).map lift
 have nz (p:K[X]) (pn:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have nzF (p:L[X]) (pn:p≠0):J p≠0:=fun z=>pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have Mn:Ndom≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have df:diff=((data.num*data.den).derivative).map jK:=by
  unfold diff P₀ Q₀
  rw[<-Polynomial.map_mul,derivative_map]
 have diffNe:diff≠0:=df.symm ▸ nz _ data.derivative_ne
 have qf:J q₀=aux*(J P₀)^2:=by
  simpa only [q₀,aux,A₀,M₀,P₀,map_pow,map_mul,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.wronskian_form
 have ane:aux≠0:=div_ne_zero (nzF _ (nz _ data.auxiliary_ne)) (nzF _ (nz _ Mn))
 have qOrd (x:L):(q₀.rootMultiplicity x:ℤ)=ord x aux+2*(P₀.rootMultiplicity x:ℤ):=by
  have e:=congrArg (ord x) qf
  rw[ord_algebraMap,ord_mul _ ane (pow_ne_zero 2 (nzF _ (nz _ data.qmN))),
   ord_pow _ (nzF _ (nz _ data.qmN)),ord_algebraMap] at e
  norm_num only [Nat.cast_ofNat] at e
  exact e
 have contact (x:L) (h:0<(P₀.rootMultiplicity x:ℤ)):
  (P₀.rootMultiplicity x:ℤ)-1<=diff.rootMultiplicity x:=by
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (P₀*Q₀) x diffNe
  rw[rootMultiplicity_mul (mul_ne_zero (nz _ data.qmN) (nz _ data.den_ne))] at e
  change P₀.rootMultiplicity x+Q₀.rootMultiplicity x-1<=diff.rootMultiplicity x at e
  omega
 let cost (x:L):ℤ:=(d₀.rootMultiplicity x:ℤ)+(if x∈miss then 1 else 0)
 have lowerCost (x:L):5*cost x<=2*(q₀.rootMultiplicity x:ℤ):=by
  unfold cost
  split_ifs with h
  ·obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
   have nh:=(Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
   have e:=uAzt S p dataq r n d bn qn dn vRep p2 q2 r2 centre i nh (by have:=small i;omega) hi
   change 5*((((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+1)<=
    2*((q₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
   unfold q₀
   simp only[<-eq_rootMultiplicity_map (jK).injective]
   omega
  ·have e:=qOJ S dataq r n d qn dn cop vRep r2 centre x
   simp only[add_zero]
   exact e
 have point (x:L) (_:x∈sites):cost x+(if x∈triple then (1:ℤ) else 0)<=
  (ord x aux).toNat+(diff.rootMultiplicity x:ℤ):=by
  by_cases ht:x∈triple
  ·rw[if_pos ht]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ht
   have hk:3<=D.k i:=le_of_eq (Finset.mem_filter.mp hi).2.symm
   have ha:1<=ord (lift i) aux:=by
    unfold aux
    rw[uo4 _ (nz _ data.auxiliary_ne) (nz _ Mn)]
    change 1<=((A₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-
     (M₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
    unfold A₀ M₀
    simp only[<-eq_rootMultiplicity_map (jK).injective]
    rw[uA8O i]
    have h:=data.auxiliary_three i hk
    omega
   have hcost:5*cost (lift i)+4<=2*(q₀.rootMultiplicity (lift i):ℤ)\/cost (lift i)=0:=by
    have high:i∈ugY D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    by_cases hm:i∈u4v D n d
    ·left
     have here:lift i∈miss:=Finset.mem_map.mpr ⟨i,hm,rfl⟩
     have h:=uAzt S p dataq r n d bn qn dn vRep p2 q2 r2 centre i
      (by omega) (by have:=small i;omega) hm
     unfold cost
     rw[if_pos here]
     change 5*(((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)+1)+4<=
      2*((q₀.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
     unfold q₀
     simp only[<-eq_rootMultiplicity_map (jK).injective]
     omega
    ·right
     have absent:lift i∉miss:=by
      intro h
      obtain ⟨j,hj,eq⟩:=Finset.mem_map.mp h
      exact hm (lift.injective eq ▸ hj)
     have ok:d.eval (BinaryIRSProfile.domain i)≠0:=by
      intro root
      have ne:=uAuR cop root
      apply hm
      exact Finset.mem_filter.mpr ⟨high,by rw[root,mul_zero];exact ne⟩
     unfold cost
     rw[if_neg absent,add_zero]
     change (((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)=0
     rw[<-eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero ok,Nat.cast_zero]
   have eq:=qOrd (lift i)
   have ct:=contact (lift i)
   by_cases hp:0<(P₀.rootMultiplicity (lift i):ℤ)
   ·have h:=ct hp;omega
   ·omega
  ·rw[if_neg ht,add_zero]
   have e:=uBl3 (cost x) (q₀.rootMultiplicity x) (ord x aux) (P₀.rootMultiplicity x)
    (diff.rootMultiplicity x) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (qOrd x) (lowerCost x) (contact x)
   omega
 have all:=Finset.sum_le_sum point
 have ds:=ujo d₀ sites Finset.subset_union_left
 have ds':d₀.natDegree=d.natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have ms:(sites.filter (fun x=>x∈miss))=miss:=by
  ext x
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,
   fun h=>Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ h),h⟩⟩
 have times:(∑ x∈sites,if x∈triple then (1:ℤ) else 0)=(D.n3:ℤ):=
  u8w D small sites
   (show triple⊆sites from Finset.subset_union_right.trans Finset.subset_union_right)
 have part:(∑ x∈sites,cost x)=(d.natDegree:ℤ)+miss.card:=by
  simp only[cost,Finset.sum_add_distrib,<-Nat.cast_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,nsmul_eq_mul,mul_one,ms,ds,ds']
 rw[Finset.sum_add_distrib,part,times,Finset.sum_add_distrib,<-Nat.cast_sum,<-Nat.cast_sum] at all
 have diffDeg:=uj9 diff sites
 have diffDeg':diff.natDegree=(data.num*data.den).derivative.natDegree:=by rw[df,natDegree_map_eq_of_injective (jK).injective]
 have auxLower (x:L): -(if x∈low then (1:ℤ) else 0)<=ord x aux:=by
  unfold aux
  rw[uo4 _ (nz _ data.auxiliary_ne) (nz _ Mn)]
  by_cases original: ∃ i:I,jK (BinaryIRSProfile.domain i)=x
  ·obtain ⟨i,rfl⟩:=original
   change -(if lift i∈low then (1:ℤ) else 0)<=(A₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)-
    (M₀.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
   unfold A₀ M₀
   simp only[<-eq_rootMultiplicity_map (jK).injective]
   rw[uA8O i,Nat.cast_one]
   by_cases hi:2<=D.k i
   ·have positive:=(rootMultiplicity_pos data.auxiliary_ne).mpr (data.auxiliary_high_roots i hi)
    split_ifs<;>omega
   ·have here:lift i∈low:=Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
     fun h=>hi (Finset.mem_filter.mp h).2⟩,rfl⟩
    rw[if_pos here]
    omega
  ·have h:=u0m x (fun i y=>original ⟨i,y⟩)
   change M₀.eval x≠0 at h
   rw[rootMultiplicity_eq_zero h,Nat.cast_zero,sub_zero]
   split_ifs<;>omega
 have negBudget:(ratModel aux).denom.natDegree<=low.card:=by
  let support:=(ratModel aux).denom.roots.toFinset
  have e:=uxK aux support Finset.Subset.rfl
  have lo (x:L) (_:x∈support):(-ord x aux).toNat<=(if x∈low then 1 else 0):=by
   have h:=auxLower x
   split_ifs at h ⊢<;>omega
  have h:=Finset.sum_le_sum lo
  rw[e,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
  exact h.trans (Finset.card_le_card (fun x hx=>(Finset.mem_filter.mp hx).2))
 have posBudget:=uDg5 aux sites
 have auxDeg:spatialDegree aux=spatialDegree (rationalOdd (udN D))-2*(data.den.natDegree:ℤ):=by
  have eq:aux=extend jK (planeMap data.auxiliary/planeMap Ndom):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  have nez (P:K[X]) (h:P≠0):planeMap P≠0:=fun z=>h
   ((IsFractionRing.injective K[X] E) (by simpa using z))
  rw[eq,uec jK _ (div_ne_zero (nez _ data.auxiliary_ne) (nez _ Mn)),data.auxiliary_degree]
 have numDeg:((ratModel aux).num.natDegree:ℤ)=spatialDegree aux+(ratModel aux).denom.natDegree:=by
  unfold spatialDegree RatFunc.intDegree
  omega
 have lowCard:low.card=D.n0+D.n1:=by
  unfold low
  rw[Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
   BinaryIRSProfile.card_index,uk0]
  have h:=D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at h
  omega
 rw[diffDeg'] at diffDeg
 rw[lowCard] at negBudget
 have mc:miss.card=(u4v D n d).card:=Finset.card_map lift
 rw[mc] at all
 have de:=data.derivative_degree
 have ph:=data.odd_degree
 have pc:=data.plane_excess
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end UnitNativePlaceNonflatRatioCost6407
