import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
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
open Residual6477
def inputs (p:Plan):Data:=capture p.b p.s p.r p.u p.x p.J
def cost (l:LocalData) (q T H:ℤ):ℤ:=
 l.1*(T+1)-q*l.2.1-(l.2.2.1*(T-H+1)-q*l.2.2.2)
def slope (M:Fin 8->ℕ) (q h T:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
def intercept (M:Fin 8->ℕ) (q h T:ℤ):ℤ:=
 -(T+1)*M 3+q*M 4+h*M 5
def seedSlope (M:Fin 8->ℕ) (q h T:ℤ):ℤ:=
 -((T+1)*M 2-q*M 6-h*M 7)
def corner (p:Plan) (d:Data) (q H h:ℕ):Row:=
 let T:ℤ:=p.T*q
 let S:=slope d.src q h T
 let C:=slope d.cof q h (T-H)
 let R:=cost d.reg q T H+(feeRows (p.b+p.r) p.s p.r p.J:ℤ)*(T+p.s*H+1)-p.refund*q
 let B (u:ℤ):=2*((S-C)*(u-p.r)+R)
 let X0:ℤ:=2*(p.b*1476740+p.r*2097152)
 ⟨C,B 0-2*cost d.zero q T H,B 0-2*cost d.one q T H,
  B p.u-2*cost d.three q T H,seedSlope d.src q h T-seedSlope d.cof q h (T-H),
  B p.x-2*(cost d.exc q T H+p.L*(T+1)+p.U*H),0,
  S*X0+intercept d.src q h T-C*(X0-5242873)-intercept d.cof q h (T-H)-2*2097152*R⟩
private theorem expandMargin (S C A B a b r u y l k i j g X0:ℤ) (x:Point) :
 let W:=2*(X0+r*(2097152-x.n-x.m-x.v-x.e)+u*x.v+y*x.e)-1
 let R:=2097152-x.n-x.m-x.v-x.e
 let Y0:=2*(X0+r*2097152)
 let F (d:ℤ):=2*((S-C)*(d-r)+g)
 (Row.mk C (F 0-2*l) (F 0-2*k) (F u-2*j) (a-b) (F y-2*i) 0
  (S*Y0+A-C*(Y0-5242873)-B-2*2097152*g)).eval x=
 (W+1)*S+A+x.z*a-((W-(x.t+5242874)+2)*C+B+x.z*b)-
  2*(x.n*l+x.m*k+x.e*i+R*g+x.v*j):=by
 dsimp only [Row.eval]
 ring
theorem corner_eq (p:Plan) (q H h:ℕ) (x:Point) :
 (corner p (inputs p) q H h).eval x=p.rawMargin q H h x.t x.n x.m x.v x.e x.z:=by
 unfold corner
 dsimp only
 rw [expandMargin]
 simp only [inputs,capture,slope,intercept,seedSlope,cost,sample,Plan.rawMargin,
  Plan.sourcePart,Plan.cofactorPart,Plan.part,Plan.groupedDebt,Plan.affineWeight,
  Plan.localCost,Nat.cast_mul]
 ring
def need (p:Plan):Row:=
 ⟨1,2*p.r,2*p.r,2*((p.r:ℤ)-p.u),(p.s:ℤ)-1,2*((p.r:ℤ)-p.x),0,
  1048575*((p.J:ℤ)+p.s)+1-2*(p.b*1476740+p.r*2097152:ℤ)⟩
theorem widths {p:Plan} {x:Point} (hp:p.Valid) (d:Domain x)
 (h:(need p).eval x<=0):p.Width x.t x.n x.m x.v x.e x.z:=by
 have hs:1<=p.s:=le_trans (by decide) hp.depth
 have hj:=hp.degree
 have he:(need p).eval x=
  1048575*((p.J:ℤ)+p.s)+p.s*x.z-p.affineWeight x.n x.m x.v x.e+x.t-x.z:=by
  dsimp only [need,Row.eval,Plan.affineWeight]
  ring
 rw [he] at h
 have:=d.ht
 unfold Plan.Width
 push_cast [Nat.cast_sub hs,Nat.cast_sub hj]
 simp only [sub_mul,one_mul]
 constructor <;> omega
abbrev GoodWidth (p:Plan) (a b c:ℕ):=
 (Row.mix a saved (Row.mix b charge (Row.scale c dent))).Dominates (Row.scale 925258 (need p))
theorem enough {x:Point} (d:Domain x) (h:saved.eval x<=0)
 {p:Plan} {a b c:ℕ} (check:GoodWidth p a b c):(need p).eval x<=0:=by
 have z:=(Row.mono d.nn check).trans (Row.combine a h (Row.combine b d.ev (Row.times c d.dt)))
 rw [Row.atScale] at z
 omega
abbrev Minor (p:Plan) (d:Data) (r:Row) (q H h:ℕ):Prop:=
 let v:=corner p d q H h
 0 < v.t.toNat/\(Row.scale 100000000000000 v).Dominates (Row.scale v.t.toNat r)
abbrev Corners (p:Plan) (d:Data) (r:Row) (q:ℕ):Prop:=
 Minor p d r q (5*q) 0/\Minor p d r q (42*q) 0/\Minor p d r q (42*q) (37*q)
theorem positive {p:Plan} {r:Row} {x:Point} {q H h:ℕ}
 (hx:x.Nonneg) (pos:0 < r.eval x) (ok:Minor p (inputs p) r q H h) :
 0 < p.rawMargin q H h x.t x.n x.m x.v x.e x.z:=by
 rw [<- corner_eq]
 exact Row.promote hx pos ok.1 ok.2
structure Quote where
 p:Plan
 wit:ℕ->CapWitness
 cut:ℕ
 row:Row
def Quote.bill (g:Quote):ℕ:=g.p.s*g.cut+2*g.p.x*285962-1
abbrev Quote.priced (g:Quote) (q:ℕ):Prop:=
 uhe.allowance g.p.b (g.p.J+4*g.p.s) g.p.W g.bill q
  ((g.p.T+g.p.s*42)*q) (5936200000000000000*q) (g.wit q)=true
structure Checked (g : Quote) : Prop where
 valid:g.p.Valid
 rate:g.p.cap=5936200000000000000
 full:g.p.D=g.p.s*82300+2*g.p.x*285962-1
 price : ∀ q,q=1\/q=2->g.priced q
 space : ∀ x,Domain x->saved.eval x ≤ 0->(need g.p).eval x ≤ 0
 corners : ∀ q,q=1\/q=2->Corners g.p (inputs g.p) g.row q
theorem Checked.pass {g:Quote} (c:Checked g) {x:Point} {q:ℕ}
 (hq:q=1\/q=2) (d:Domain x) (hs:saved.eval x<=0) (h:0 < g.row.eval x) :
 g.p.Pass q x.t x.n x.m x.v x.e x.z:=by
 obtain ⟨a,b,e⟩:=c.corners q hq
 exact ⟨widths c.valid d (c.space x d hs),positive d.nn h a,positive d.nn h b,positive d.nn h e⟩
end Guard77
namespace Guard77
structure Family where
 u₀ : I->K
 u₁ : I->K
 q:ℕ
 hq:q=1\/q=2
 f:Model u₀ u₁ q
 window:ResidualWindow f
 kcap : ∀ i,f.k i ≤ 3
 hi:f.WF<=5669630
 n3:(three f).card<=95320
 d:K[X][X]
 red:IsReduced ((f.F.coeff 1).coeff 4) d
 S:Finset K
 P:K->K[X]
 Az:K->Finset I
 native : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z))
 gap : ∀ z ∈ S,G_val f.WF f.k (Az z) < 82301
namespace Family
variable (b : Family)
def pt:Point:=
 ⟨(b.f.WF:ℤ)-5242874,count b.f.k 0,count b.f.k 1,count b.f.k 3,
  b.d.natDegree,exceptionalCount b.f,0⟩
def Paid:Prop:=
 FamilyPayment b.u₀ b.u₁ b.q b.S b.P b.Az (5936200000000000000*b.q+2097152*(42*b.q))
theorem base (d:Domain b.pt):b.Paid\/saved.eval b.pt<=0:=by
 by_cases hs:saved.eval b.pt<=0
 ·exact .inr hs
 left
 apply uAC0.pay b.hq b.f b.window b.kcap b.hi b.n3 b.d b.red b.S b.P b.Az b.native b.gap
 refine uAC0.cross_pass b.q b.hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  d.plane d.ec d.tight d.upper d.ht ?_
 dsimp only [saved,Row.eval,pt] at hs
 omega
theorem redeem {g:Quote} (c:Checked g) (full:g.cut=82300) (d:Domain b.pt)
 (hs:saved.eval b.pt<=0) (h:0 < g.row.eval b.pt):b.Paid:=by
 have pass:=c.pass (x:=b.pt) b.hq d hs h
 have price:=c.price b.q b.hq
 unfold Quote.priced Quote.bill at price
 rw [full,<- c.full,<- c.rate] at price
 unfold Paid
 rw [<- c.rate]
 exact g.p.pay c.valid g.wit b.hq price b.f b.window b.kcap b.hi b.n3 b.d b.red b.S b.P b.Az
  b.native b.gap pass
end Family
end Guard77
namespace uAQM
open Guard77
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,830,9845336383,180,155,428010,8532264808,(if q=1 then 18375504039 else 32485977065),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5180 25901 27690102803 217185523 q (695643149*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5180,2632,1205,1195,1,15373,695532605,27690102803,217185523,5936200000000000000,175721361480,5266,47409798⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252],
  ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140],
  (55739913866,245946635347210,55723247650,245850925128410),
  (55739913866,245946635347210,55699447706,245709730007154),
  (55763726803,246087938670938,55699447706,245709730007154),
  (88253786601,458855623108050,88166076460,458250035340762),
  (87952503556,456712501376570,87834921262,455895343285618)⟩
private theorem readData:inputs plan=values:=
 readAll 5180 2632 1205 1195 1 15373 values (by decide +kernel)
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999983006438*t+2353462183510*n₀+1176601696122*n₁-1106199112503*n₃-85639602583*tau+119017394*E<=290350044837806083
private def floor77:Row:=
 ⟨999983006438,2353462183510,1176601696122,-1106199112503,-85639602583,119017394,0,-290350044837806083⟩
private abbrev Lower (d:Data) (q H h:ℕ):=
 let r:=corner plan d q H h
 let a:=if q=1 then 2813161956 else 5626323908
 0 < (a:ℕ)/\(Row.scale 100000 r).Dominates (Row.scale a floor77)
private theorem lower (q:ℕ) (hq:q=1\/q=2) :
 Lower (inputs plan) q (5*q) 0/\Lower (inputs plan) q (42*q) 0/\Lower (inputs plan) q (42*q) (37*q):=by
 rw [readData]
 rcases hq with rfl|rfl <;> decide +kernel
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 let x:Point:=⟨t,n₀,n₁,n₃,tau,E,0⟩
 have nn:x.Nonneg:=⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩
 have f:0 < floor77.eval x:=by dsimp only [floor77,Row.eval,x];omega
 have pos (H u:ℕ) (c:Lower (inputs plan) q H u):0 < plan.rawMargin q H u t n₀ n₁ n₃ E tau:=by
  change 0 < plan.rawMargin q H u x.t x.n x.m x.v x.e x.z
  rw [<- corner_eq]
  exact Row.promote nn f c.1 c.2
 obtain ⟨a,b,c⟩:=lower q hq
 exact bad ⟨width,pos _ _ a,pos _ _ b,pos _ _ c⟩
theorem dropE (t n₀ n₁ n₃ E tau:ℤ) (he:0<=E) (paidOut:1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E<290400902475):
 1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau<290400902475:=by
 omega
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end uAQM
namespace Guard77
namespace p143
def plan:Plan:=⟨5945,2922,1367,1417,2,17651,625300405,31331301119,241624447,5936200000000000000,256414213002,11696,120337227⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![51587970,530646754206,4160180942,556422844934427066,7166611774594496457738,83372627096777911027,79510417674744,6079063867502],
  ![51558632,530216079624,4155911900,555971250403241216,7159093468213302210784,83267462795382834430,79410125073960,6070747774660],
  (82077270911,412433413040865,82055025650,412289165705615),
  (82077270911,412433413040865,82024556596,412082686879594),
  (82138244490,412846720549911,82055025650,412289165705615),
  (129205965645,764745282123106,129092684045,763855847592490),
  (131136824870,780477832476506,130983634421,779257967536589)⟩
private theorem readData:inputs plan=values:=
 readAll 5945 2922 1367 1417 2 17651 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,923,10722973686,187,142,428023,9489952038,(if q=1 then 20210828572 else 35677789461),0,0⟩,82300,
  ⟨100000000000000,236362568869440,118170042378960,-110325354938015,-8280342370175,22155344356,0,-29141344834182811351⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2922) (b:=2435272992) (c:=2921074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p143
namespace p172
def plan:Plan:=⟨5636,2919,1364,1278,3,16760,624466567,30378313675,241949471,5936200000000000000,238926782050,17532,172576270⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![48933740,481471304120,4147384040,504858701311066080,6205107425440080601260,79234828849360498550,75564301960760,6054145450360],
  ![48905305,481069261783,4143123759,504437129833492732,6198381289393561057380,79133887461849542983,75468036648365,6045854942561],
  (72878986174,351488673580170,72859408705,351365166339187),
  (72878986174,351488673580170,72830770194,351179785614546),
  (72964961800,352045401265970,72888053053,351550612858492),
  (117389008940,670645077230870,117282981598,669840378048935),
  (114261782125,646340223619620,114121617880,645278985784662)⟩
private theorem readData:inputs plan=values:=
 readAll 5636 2919 1364 1278 3 16760 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,924,10801171661,180,141,428024,9502666172,(if q=1 then 20301740681 else 35853254793),0,0⟩,82300,
  ⟨100000000000000,234214011918737,117095162498497,-110318446682774,-8711678412466,31584050565,0,-28981246169682877418⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2919) (b:=2427964030) (c:=2918074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p172
namespace p201
def plan:Plan:=⟨6007,3048,1443,1386,2,17846,599609238,32090760095,251994247,5936200000000000000,281954694476,12200,127480857⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![54406580,568371942608,4721798024,595980526818154332,7784500124160835606500,95905185685360650898,91462409917080,7197202380776],
  ![54376543,567922212220,4717152872,595508950849514383,7776517237696527243572,95788578974338543942,91351204972104,7187763429880],
  (86827426908,444144016982722,86805002560,443994779258866),
  (86827426908,444144016982722,86773033523,443774878949248),
  (86891401205,444584181680490,86805002560,443994779258866),
  (139323820299,843985359196776,139204852172,843028556103734),
  (137009320593,824843567945530,136851315151,823570445561400)⟩
private theorem readData:inputs plan=values:=
 readAll 6007 3048 1443 1386 2 17846 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,963,11041933731,186,137,428028,9896304370,(if q=1 then 20936140949 else 36925239497),0,0⟩,82300,
  ⟨100000000000000,235147033151799,117562408052316,-110407862863416,-8542981840721,20630916887,0,-29042370148676773463⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3048) (b:=2572001924) (c:=3047074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p201
namespace p215
def plan:Plan:=⟨5823,2949,1406,1346,1,17283,621067330,31082209627,243274623,5936200000000000000,256855303325,5900,59687350⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![50979158,515692415378,4276553050,540742099298960508,6839524072561479075728,84115117213260196525,80218512430100,6306846066950],
  ![50950080,515270894400,4272204750,540300103007797440,6832279256960993806080,84009432142771281575,80117723184400,6298297309150],
  (78972480899,391411992793952,78951392948,391276077342555),
  (78972480899,391411992793952,78921401543,391076155814847),
  (79002486900,391612050827375,78921401543,391076155814847),
  (126987449090,746014651185130,126875595638,745142334751947),
  (124700244560,727671130916670,124551868775,726512354223487)⟩
private theorem readData:inputs plan=values:=
 readAll 5823 2949 1406 1346 1 17283 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,929,10752744454,185,141,428024,9554610714,(if q=1 then 20305258016 else 35834318535),0,0⟩,82300,
  ⟨100000000000000,235435523928051,117706282000807,-110586950259111,-8534820219449,10725473475,0,-29045878801197512120⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2949) (b:=2508455714) (c:=2948074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p215
end Guard77
namespace uAQM
open Guard77
def Win (x:Point):Prop:=
 0 < p143.ticket.row.eval x\/
 0 < p172.ticket.row.eval x\/
 0 < p201.ticket.row.eval x\/
 0 < p215.ticket.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice_proj:Row:=⟨-1000000,-2350477,-1175133,1103560,85519,0,0,290400902475⟩
private theorem select77_proj (x:Point) (d:Domain x)
 (h:invoice_proj.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp143,hp172,hp201,hp215⟩:=bad
 exact Row.reject d.nn
  (Row.combine 39778695610272089646782884704265 hp215
  (Row.combine 283159395527780698906322267830290 hp201
  (Row.combine 435987365350486257588695953144025 hp172
  (Row.combine 244724102031199657027996417194773 hp143
  (Row.times 100364955851973870316979752287335300000000 h))))) (by decide +kernel)
theorem cross_pass_proj (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:290400902475<=1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77_proj _ d ?_⟩
 ·dsimp only [invoice_proj,Row.eval]
  omega
private def invoice:Row:=⟨-1000000,-2350477,-1175133,1103560,85519,-146,0,290400902475⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp143,hp172,hp201,hp215⟩:=bad
 exact Row.reject d.nn
  (Row.combine 39778695610272089646782884704265 hp215
  (Row.combine 283159395527780698906322267830290 hp201
  (Row.combine 435987365350486257588695953144025 hp172
  (Row.combine 244724102031199657027996417194773 hp143
  (Row.times 100364955851973870316979752287335300000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:290400902475<=1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAQM
namespace uAQM
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p143.ticket_ok rfl d hs h
 ·exact b.redeem p172.ticket_ok rfl d hs h
 ·exact b.redeem p201.ticket_ok rfl d hs h
 ·exact b.redeem p215.ticket_ok rfl d hs h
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
 (row:290400902475<=1000000*((f.WF:ℤ)-5242874)+2350477*(count f.k 0:ℤ)+1175133*(count f.k 1:ℤ)-1103560*(count f.k 3:ℤ)-85519*(d.natDegree:ℤ)):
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
 (row:290400902475<=1000000*((f.WF:ℤ)-5242874)+2350477*(count f.k 0:ℤ)+1175133*(count f.k 1:ℤ)-1103560*(count f.k 3:ℤ)-85519*(d.natDegree:ℤ)+146*(exceptionalCount f:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 let b:Family:=⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩
 have dom:Domain b.pt:=⟨⟨(Int.natCast_nonneg _).trans ht,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 exact dispatch77 b dom (select77 _ dom (by dsimp only [b,Family.pt,invoice,Row.eval];omega))
end uAQM
end ProximityPrize.SubmissionBinaryLower
