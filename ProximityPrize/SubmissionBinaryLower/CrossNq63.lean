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
namespace p124
def plan:Plan:=⟨4421,2892,1308,762,1,13203,633277591,26566696715,238583523,5936200000000000000,169137363806,5786,46565728⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem readData:inputs plan=values:=computed
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,911,10761203661,158,140,428025,9370695000,(if q=1 then 20129801509 else 35575354766),0,0⟩,82300,
  ⟨100000000000000,224099649308852,112034766198829,-109177142530523,-10956951301706,7865545395,0,-28328563330535408354⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2892) (b:=2328874084) (c:=2891074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p124
namespace p183
def plan:Plan:=⟨4509,2945,1326,1660,1,13444,621925817,27242713643,242945423,5936200000000000000,177575326565,5892,48284940⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem readData:inputs plan=values:=computed
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,928,10897011508,160,138,428027,9541625584,(if q=1 then 20436539940 else 36103367625),0,0⟩,82300,
  ⟨100000000000000,224530627629150,112250529895972,-113713557156418,-10957677987571,7658345543,0,-28334813623011479186⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2945) (b:=2360538570) (c:=2944074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p183
namespace p197
def plan:Plan:=⟨4407,2893,1303,707,3,13144,630046655,26519483859,239809671,5936200000000000000,167455712136,17376,139398988⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem readData:inputs plan=values:=computed
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,916,10879701938,156,139,428026,9418733914,(if q=1 then 20296338700 else 35884409600),0,0⟩,82300,
  ⟨100000000000000,224238282228494,112104014776699,-109353873727806,-11009955040488,22720344211,0,-28321578925901787577⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2893) (b:=2315889438) (c:=2892074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p197
namespace p211
def plan:Plan:=⟨4618,2982,1343,842,1,13755,614238728,27579678515,245990523,5936200000000000000,186539883729,5966,49929454⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem readData:inputs plan=values:=computed
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,940,10762788665,164,137,428028,9660961963,(if q=1 then 20421653476 else 36013927150),0,0⟩,82300,
  ⟨100000000000000,225255754484964,112613431848393,-109725394198486,-10844414566623,7676009508,0,-28365424831065965030⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2982) (b:=2390849084) (c:=2981074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p211
end Guard77
namespace uAQb
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p124.ticket_ok rfl d hs h
 ·exact b.redeem p183.ticket_ok rfl d hs h
 ·exact b.redeem p197.ticket_ok rfl d hs h
 ·exact b.redeem p211.ticket_ok rfl d hs h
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
theorem pay77_proj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:283326868238<=1000000*((f.WF:ℤ)-5242874)+2244772*(count f.k 0:ℤ)+1122289*(count f.k 1:ℤ)-1101832*(count f.k 3:ℤ)-109671*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass_proj q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
theorem pay77_full {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:283326868238<=1000000*((f.WF:ℤ)-5242874)+2244772*(count f.k 0:ℤ)+1122289*(count f.k 1:ℤ)-1101832*(count f.k 3:ℤ)-109671*(d.natDegree:ℤ)+128*(exceptionalCount f:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAQb
namespace Guard77
namespace p132
def plan:Plan:=⟨6618,3070,1387,1560,1,19428,596672646,34030170963,253232923,5936200000000000000,302887507839,6142,69094429⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![59656745,671063813515,4824764415,703660646698298540,9932239399738560393980,106055742091044080865,101142744390685,7407221336065],
  ![59625038,670558086803,4820051965,703130354389737978,9922602740771661281418,105929411359393494675,101022265887845,7397576519685],
  (108127100136,597062460642573,108098901939,596864386193297),
  (108127100136,597062460642573,108062984952,596595546654848),
  (108163033430,597331469048980,108062984952,596595546654848),
  (163869252845,1053766853423950,163736171829,1052633450014502),
  (171650617596,1123327708257693,171467662215,1121726951944370)⟩
private theorem readData:inputs plan=values:=
 readAll 6618 3070 1387 1560 1 19428 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,967,10999583424,198,138,428027,9944886808,(if q=1 then 20942373080 else 36913416239),0,0⟩,82300,
  ⟨100000000000000,240933495242516,120456545901302,-112256962976743,-7903854963528,10648044431,0,-29316945218616410370⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3070) (b:=2469540796) (c:=3069074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p132
namespace p191
def plan:Plan:=⟨6470,3034,1382,1526,1,18993,603727300,33420216147,250270123,5936200000000000000,290014032939,6070,66854980⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![57637293,634773914758,4657041334,665607970246003318,9193882222467417232403,100156813079645801699,95517081444972,7065895388310],
  ![57606165,634287078900,4652438756,665097486412217445,9184795700684397928065,100035874648384993962,95401745445904,7056585908220],
  (101912779660,551467434888950,101885941209,551282205108966),
  (101912779660,551467434888950,101851288780,551028269681095),
  (101947448064,551721532561575,101851288780,551028269681095),
  (155615984687,982911785286238,155487476859,981836446560326),
  (161878500839,1037788203824350,161702501818,1036279431168195)⟩
private theorem readData:inputs plan=values:=
 readAll 6470 3034 1382 1526 1 18993 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,956,10912723028,196,139,428026,9828775665,(if q=1 then 20739401541 else 36565527569),0,0⟩,82300,
  ⟨100000000000000,240596704514921,120287913327651,-112351291673230,-7990108152402,10654406022,0,-29283741693143692485⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3034) (b:=2461405440) (c:=3033074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p191
namespace p205
def plan:Plan:=⟨6471,3007,1363,1510,2,18987,607728451,33295350879,248619947,5936200000000000000,284332964333,12036,132386980⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![57106410,627984911794,4533833568,658489193039180344,9085501953669783726254,97414337024218518000,92901649618368,6817751662752],
  ![57075396,627501170100,4529312544,657981953667553788,9076489904296093281996,97295825959923717456,92788628539392,6808688516640],
  (101221332708,546719674910208,101194391172,546534484652616),
  (101221332708,546719674910208,101160000570,546282731637285),
  (101290151827,547223581966784,101194391172,546534484652616),
  (153700604129,967413221292022,153573095427,966350272546913),
  (160028085653,1022703540120088,159853468000,1021211481613277)⟩
private theorem readData:inputs plan=values:=
 readAll 6471 3007 1363 1510 2 18987 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,950,10762075664,198,140,428025,9764116505,(if q=1 then 20524095017 else 36167243863),0,0⟩,82300,
  ⟨100000000000000,240999321948371,120489216675321,-112377559621744,-7921509912630,21425854341,0,-29312923760865065809⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3007) (b:=2425233038) (c:=3006074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p205
namespace p44
def plan:Plan:=⟨4900,2200,923,1200,400,14342,368985598,24867144799,409829599,5936200000000000000,108539113397,2080000,18731746200⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![31561772,261039528112,1775877400,273719488479979300,2844581016604909495100,28755639392877833150,27423543688200,1953910017400],
  ![31538631,260769288108,1773457400,273436121609003631,2840799687733371750308,28708085678476894250,27378192883800,1950360682600],
  (42756063750,173578118333550,42740409950,173497902642750),
  (42756063750,173578118333550,42721273750,173392301788950),
  (50766543950,219390562186750,50705902549,219042479541752),
  (62302491976,290637235371998,62232581969,290205603001070),
  (68899984350,333971065893150,68800537547,333327133406358)⟩
private theorem readData:inputs plan=values:=
 readAll 4900 2200 923 1200 400 14342 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,1565,11051991040,144,88,428077,16081035590,(if q=1 then 27130929478 else 46222437167),0,0⟩,82300,
  ⟨100000000000000,242675836334504,121324071789621,-112597989968536,-7673552679166,2887379837816,0,-29433036050594819653⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2200) (b:=899545068) (c:=2199074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p44
end Guard77
namespace uAQN
open Guard77
def Win (x:Point):Prop:=
 0 < p132.ticket.row.eval x\/
 0 < p191.ticket.row.eval x\/
 0 < p205.ticket.row.eval x\/
 0 < p44.ticket.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice_proj:Row:=⟨-1000000,-2409906,-1204858,1123419,78860,0,0,293222141077⟩
private theorem select77_proj (x:Point) (d:Domain x)
 (h:invoice_proj.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp132,hp191,hp205,hp44⟩:=bad
 exact Row.reject d.nn
  (Row.combine 1082873415128276751430480361 hp205
  (Row.combine 617988485372055105691452001 hp191
  (Row.combine 2688068698931625414726597216 hp132
  (Row.combine 163694713462158274145868983031942000000 d.dt
  (Row.times 438729365229733568910707088816968058 h))))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:293222141077<=1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77_proj _ d ?_⟩
 ·dsimp only [invoice_proj,Row.eval]
  omega
private def invoice:Row:=⟨-1000000,-2409906,-1204858,1123419,78860,-147,0,293222189247⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp132,hp191,hp205,hp44⟩:=bad
 exact Row.reject d.nn
  (Row.combine 1002258424018660879498882431426174747800 hp205
  (Row.combine 587256573086121218354219158011093178981 hp191
  (Row.combine 2520834434787441616377778601992909096168 hp132
  (Row.combine 2028251148870719549245114968953317769 hp44
  (Row.combine 153404277580183792075101431541826669182671998000000 d.dt
  (Row.times 411084364026529259585937429208371207402617328002 h)))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:293222189247<=1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQN
namespace uAQN
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p132.ticket_ok rfl d hs h
 ·exact b.redeem p191.ticket_ok rfl d hs h
 ·exact b.redeem p205.ticket_ok rfl d hs h
 ·exact b.redeem p44.ticket_ok rfl d hs h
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
theorem pay77_proj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:293222141077<=1000000*((f.WF:ℤ)-5242874)+2409906*(count f.k 0:ℤ)+1204858*(count f.k 1:ℤ)-1123419*(count f.k 3:ℤ)-78860*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass_proj q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
theorem pay77_full {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:293222189247<=1000000*((f.WF:ℤ)-5242874)+2409906*(count f.k 0:ℤ)+1204858*(count f.k 1:ℤ)-1123419*(count f.k 3:ℤ)-78860*(d.natDegree:ℤ)+147*(exceptionalCount f:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 let b:Family:=⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩
 have dom:Domain b.pt:=⟨⟨(Int.natCast_nonneg _).trans ht,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 exact dispatch77 b dom (select77 _ dom (by dsimp only [b,Family.pt,invoice,Row.eval];omega))
end uAQN
end ProximityPrize.SubmissionBinaryLower
