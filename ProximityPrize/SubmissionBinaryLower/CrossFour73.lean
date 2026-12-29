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
namespace uAQh
theorem uqL:rankKerD 4676 2770=46186476111/\localMoment 4676 2770=0xadfe494ed6e4:=
 Guard77.readRank (by decide +kernel)
theorem uqK:rankKerD 4676 2769=46173723914/\localMoment 4676 2769=0xaded96f2c704:=
 Guard77.readRank (by decide +kernel)
theorem uqM:rankKerD 4677 2770=46208553533/\localMoment 4677 2770=0xae1a80698493:=
 Guard77.readRank (by decide +kernel)
theorem uqJ:rankKerD 4675 2769=46151658615/\localMoment 4675 2769=0xadd16589f767:=
 Guard77.readRank (by decide +kernel)
theorem uqQ:rankKerD 5951 2770=78835450836/\localMoment 5951 2770=391731396932745:=
 Guard77.readRank (by decide +kernel)
theorem uqP:rankKerD 5949 2769=78754430180/\localMoment 5949 2769=391195144667105:=
 Guard77.readRank (by decide +kernel)
theorem uqO:rankKerD 5393 2770=63438284811/\localMoment 5393 2770=292178418698223:=
 Guard77.readRank (by decide +kernel)
theorem uqN:rankKerD 5390 2769=63342204845/\localMoment 5390 2769=291587257995500:=
 Guard77.readRank (by decide +kernel)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (19158210079:ℤ)-2550*(n₀+n₁)+(-1116)*n₃-2548*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2770:ℤ)*(T+1)-q*(localMoment m 2770) -
  ((rankKerD (m-k) 2769:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2769))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=640137056*q
 (W+1)*((T+1)*38651246-q*323114756185-h*3544241315) -
  (T+1)*0x4b3b1e6d43e5f60+q*0xbe9539fb5392b12299+h*0x316ec1e58b2409988 -
  tau*((T+1)*3544241315-q*54351828065215-h*4909661720965)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=640137056*q
 (W-WF+2)*((T-H+1)*38626217-q*322808954459-h*3540404865) -
  (T-H+1)*0x4b28e4449d0158f+q*0xbe58a7b4b7e31796b5+h*0x315d5993575a16fa8 -
  tau*((T-H+1)*3540404865-q*54277063322075-h*4902577074785)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=640137056*q
 n₀*localCost q T H 4676 0 +
 n₁*localCost q T H 4676 1 +
 nₑ*localCost q T H 4677 2 +
 nᵣ*localCost q T H 5951 2 +
 n₃*localCost q T H 5393 3 +
 nᵣ*((feeRows 5951 2770 1275 13950)*((T:ℤ)+2770*H+1)-170438907700*q) +
 nₑ*(5542*((T:ℤ)+1)+46333891*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(13950+2770)+2770*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(13950+2770-5)+2769*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
def plan:Plan:=⟨4676,2770,1275,717,1,13950,640137056,26748993479,228542923,5936200000000000000,170438907700,5542,46333891⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private theorem ufc:affineMoments 1048575 2770 13950 16721=![38651246,323114756185,3544241315,338810001944371040,3515634275926500516505,56991960750763317640,54351828065215,4909661720965]:=
 Guard77.readMoments 2770 13950 5590 1385 _ (by decide +kernel)
private theorem ufa:affineMoments 1048575 2769 13946 16716=![38626217,322808954459,3540404865,338489345953502607,3511269647303145133749,56913564320850341800,54277063322075,4902577074785]:=
 Guard77.readMoments 2769 13946 5588 1385 _ (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=⟨true,902,9510724131,180,144,428021,9270417928,(if q=1 then 18779044907 else 32923980445),0,0⟩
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
   change Plan.part (affineMoments 1048575 2770 13950 16721) q h (w+1) z _=_
   rw [ufc]
   norm_num [Plan.part,sourcePart,plan] <;> ring
  have cof : ∀ w wf,plan.cofactorPart q H h w wf z=cofactorPart q H h w wf z:=by
   intro w wf
   unfold Plan.cofactorPart
   change Plan.part (affineMoments 1048575 2769 13946 16716) q h (w-wf+2) z _=_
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
end uAQh
namespace Guard77
namespace p127
def plan:Plan:=⟨5103,3013,1403,859,2,15276,606543847,29158609935,249113747,5936200000000000000,224360902136,12060,110309812⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![46037240,420976034533,4561024413,441424876066845062,5011897304095742724190,80264771760901263921,76546534169809,6872325236821],
  ![46009913,420611124830,4556485328,441042240939188088,5006201285735394203652,80163392907968365015,76449851656296,6863207727080],
  (59876870603,270421184482240,59861662652,270328024742699),
  (59876870603,270421184482240,59835454655,270171156281471),
  (59929319064,270735210099486,59861662652,270328024742699),
  (102592810635,556712009861187,102496224974,556013940119277),
  (84621911803,429209832310787,84505653984,428421804572267)⟩
private theorem readData:inputs plan=values:=
 readAll 5103 3013 1403 859 2 15276 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,952,11108014958,168,136,428029,9783364704,(if q=1 then 20889282510 else 36887986859),0,0⟩,82300,
  ⟨100000000000000,227821723220533,113897867816432,-109394273622370,-9865938768501,18028329350,0,-28608735972385328695⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3013) (b:=2499067474) (c:=3012074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p127
namespace p186
def plan:Plan:=⟨4960,2947,1370,807,1,14834,621499231,28421359315,243110023,5936200000000000000,207455387985,5896,52421336⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![43726163,388736523202,4267860872,407619335396964919,4497913749224319835526,72979981945913150317,69599209764128,6289761588880],
  ![43699542,388390607001,4263518467,407256616377570504,4492663169981351662409,72885609486263990348,69509209075151,6281230209541],
  (55247888916,242939183062785,55233558545,242853557811040),
  (55247888916,242939183062785,55208670196,242708605470589),
  (55272790133,243084243077863,55208670196,242708605470589),
  (94890680881,501563106448595,94799001605,500917624154752),
  (77260348830,380053738729371,77150824871,379333912858704)⟩
private theorem readData:inputs plan=values:=
 readAll 4960 2947 1370 807 1 14834 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,929,10763030795,169,139,428026,9548104148,(if q=1 then 20309037791 else 35845126292),0,0⟩,82300,
  ⟨100000000000000,227787707945499,113880465222076,-109565104736793,-9937428417499,9179208154,0,-28588362257903974428⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2947) (b:=2441899206) (c:=2946074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p186
namespace p200
def plan:Plan:=⟨5089,3032,1405,579,2,15236,602766675,29151682079,250677447,5936200000000000000,225162582730,12136,110877537⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![46206203,422035909314,4647840728,442536233571872690,5016528779192256233772,81643917516509002430,77861791560088,7047290228280],
  ![46178840,421670535412,4643244216,442153111697147928,5010830681636522570296,81541265688410392074,77763895041448,7037999143336],
  (59797054289,269986974221062,59781986131,269894454835334),
  (59797054289,269986974221062,59755726520,269737461999922),
  (59849605998,270301248670118,59781986131,269894454835334),
  (102692339349,557212993345952,102595705442,556514526095158),
  (76023880742,371673237184094,75915047155,370963136328710)⟩
private theorem readData:inputs plan=values:=
 readAll 5089 3032 1405 579 2 15236 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,958,10722376599,174,136,428029,9844656161,(if q=1 then 20564935608 else 36208647313),0,0⟩,82300,
  ⟨100000000000000,227435253728213,113704599807614,-110046898327706,-9954219463183,17696793731,0,-28583069726868514160⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3032) (b:=2502178860) (c:=3031074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p200
namespace p214
def plan:Plan:=⟨4969,2966,1376,1024,2,14879,616096375,28577109583,245245647,5936200000000000000,210554495568,11872,105954639⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![44141520,393841674960,4350926244,412972468870341360,4572613464448623764400,74649032733989344106,71190942385696,6453510801220],
  ![44114778,393492789206,4346527666,412606636052549900,4567298261470997249320,74553056670324983465,71099412379060,6444813347310],
  (55745300191,245882968231404,55730945220,245796816243330),
  (55745300191,245882968231404,55705871176,245650399227683),
  (55795480022,246176077910926,55730945220,245796816243330),
  (95877560015,508432434624780,95785252551,507780364972308),
  (84541898975,428931392010732,84425930705,428144785723615)⟩
private theorem readData:inputs plan=values:=
 readAll 4969 2966 1376 1024 2 14879 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,937,10822098508,169,138,428027,9631791704,(if q=1 then 20451793060 else 36088793351),0,0⟩,82300,
  ⟨100000000000000,227327228115254,113650267676979,-109203426123727,-9971238500288,18044659602,0,-28578141691524827649⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2966) (b:=2450562140) (c:=2965074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p214
end Guard77
namespace uAQh
open Guard77
def Win (x:Point):Prop:=
 0 < p127.ticket.row.eval x\/
 0 < p186.ticket.row.eval x\/
 0 < p200.ticket.row.eval x\/
 0 < p214.ticket.row.eval x
def udx77 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2277384,-1138549,1095446,99008,0,0,285987039201⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp127,hp186,hp200,hp214⟩:=bad
 exact Row.reject d.nn
  (Row.combine 228354609048891092586106168986245 hp214
  (Row.combine 2120130710815257367655627269242547 hp200
  (Row.combine 3123445900916097535200781093494971 hp186
  (Row.combine 6991952683773855300271571414931810 hp127
  (Row.times 1246388390455410129571408594665557300000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:285987039201<=1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
 udx77 q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQh
namespace uAQh
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p127.ticket_ok rfl d hs h
 ·exact b.redeem p186.ticket_ok rfl d hs h
 ·exact b.redeem p200.ticket_ok rfl d hs h
 ·exact b.redeem p214.ticket_ok rfl d hs h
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
theorem pay77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (plane:((f.WF:ℤ)-5242874)+2*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=529398) (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962)
 (tight42:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+(count f.k 1:ℤ))<=322017000+1145*(count f.k 3:ℤ)) (upper:((f.WF:ℤ)-5242874)<=426756) (ht:(d.natDegree:ℤ)<=((f.WF:ℤ)-5242874))
 (row:285987039201<=1000000*((f.WF:ℤ)-5242874)+2277384*(count f.k 0:ℤ)+1138549*(count f.k 1:ℤ)-1095446*(count f.k 3:ℤ)-99008*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ77 hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAQh
end ProximityPrize.SubmissionBinaryLower
