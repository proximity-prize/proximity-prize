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
namespace p120
def plan:Plan:=⟨6354,3041,1441,1557,2,18876,600976006,33115869703,251418147,5936200000000000000,303482686892,12172,133414256⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![57414396,629161308087,4689345921,659722731343087386,9063559642001961922254,100293480790398283674,95647418148477,7131324543681],
  ![57383357,628677716572,4684722080,659215649446124980,9054575659561605345560,100172483030893351480,95532025569440,7121950475680],
  (98112254991,523751836027584,98086575515,523576112932570),
  (98112254991,523751836027584,98052559161,523330636814328),
  (98180325282,524243181658456,98086575515,523576112932570),
  (153463751015,963981021141555,153336511401,962921747642808),
  (158468858637,1007498151551871,158295266666,1006022078064988)⟩
private theorem readData:inputs plan=values:=
 readAll 6354 3041 1441 1557 2 18876 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,960,11096415527,191,138,428027,9873750218,(if q=1 then 20968068593 else 37000373816),0,0⟩,82300,
  ⟨100000000000000,237096993033241,118537998106686,-109991222803677,-8058191870527,21947857627,0,-29230585499020492758⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3041) (b:=2568518130) (c:=3040074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p120
namespace p150
def plan:Plan:=⟨6295,2894,1372,1585,2,18699,631305863,32267657071,239320047,5936200000000000000,276598670474,11584,125092727⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![54127150,584370240850,4041748824,612755946990832150,8309020440687949172850,85381344869216517404,81426081721696,5849420461720],
  ![54096876,583908152988,4037561206,612271413281782848,8300576937286012387800,85273830477004556387,81323547897860,5841341151690],
  (92388135580,484306474069060,92362533819,484136118971766),
  (92388135580,484306474069060,92330290825,483906829621085),
  (92452658327,484765429921238,92362533819,484136118971766),
  (142091358002,872631175101048,141970209844,871646474443556),
  (150784872275,947147036871605,150617159738,945739152952792)⟩
private theorem readData:inputs plan=values:=
 readAll 6295 2894 1372 1585 2 18699 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,914,11102818789,186,143,428022,9399652007,(if q=1 then 20500373644 else 36302031406),0,0⟩,82300,
  ⟨100000000000000,238389459570483,119184121061879,-109605046617056,-7741290047796,23900491974,0,-29366232916120769050⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2894) (b:=2445394524) (c:=2893074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p150
namespace p164
def plan:Plan:=⟨6580,3084,1485,1648,2,19537,592644272,33999409831,254957047,5936200000000000000,329740107840,12344,139644593⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![60264961,681611772708,4891060034,714720971653785036,10143993360712823965798,108107941821607339549,103099876626868,7543236742610],
  ![60233089,681100709698,4886304506,714185083837329487,10134202197095217675768,107979773116165677637,102977645293768,7533459378070],
  (107155203480,589627462588295,107127439234,589432631497011),
  (107155203480,589627462588295,107091614360,589165658423085),
  (107226891887,590161825466053,107127439234,589432631497011),
  (167176701225,1082519862461465,167041807838,1081363166505645),
  (174593490224,1149256455362647,174408457409,1147628114049201)⟩
private theorem readData:inputs plan=values:=
 readAll 6580 3084 1485 1648 2 19537 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,974,11045454739,197,137,428028,10012443155,(if q=1 then 21055800742 else 37106493331),0,0⟩,82300,
  ⟨100000000000000,237889538749570,118934633178824,-109906819135516,-7895592266477,22028129526,0,-29298144332836917964⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3084) (b:=2648606372) (c:=3083074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p164
namespace p208
def plan:Plan:=⟨6536,2995,1455,1670,1,19398,611556254,33462376803,247060423,5936200000000000000,313601192545,5992,67092424⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![58109705,650610787780,4479780984,682214119791654515,9594647814613391438680,98155402426576527585,93608385178672,6709593651040],
  ![58078328,650114287223,4475295971,681693501796116618,9585240316290694860063,98036015315417044036,93494528635659,6700638574085],
  (103138937376,560968625178285,103111303349,560777990341420),
  (103138937376,560968625178285,103076642760,560522179138265),
  (103173614033,561224600124307,103076642760,560522179138265),
  (159930663246,1022403217500855,159799505525,1021293852205995),
  (169398102031,1106887790973515,169216880154,1105305466344877)⟩
private theorem readData:inputs plan=values:=
 readAll 6536 2995 1455 1670 1 19398 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,944,10707890340,200,141,428024,9703011435,(if q=1 then 20408804623 else 35967215928),0,0⟩,82300,
  ⟨100000000000000,238697220490091,119338394850457,-109759576018506,-7722702657801,11650951895,0,-29372809384100376005⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2995) (b:=2597703434) (c:=2994074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p208
end Guard77
namespace uAYZ
open Guard77
def Win (x:Point):Prop:=
 0 < p120.ticket.row.eval x\/
 0 < p150.ticket.row.eval x\/
 0 < p164.ticket.row.eval x\/
 0 < p208.ticket.row.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2378381,-1189100,1098466,78933,0,0,293005855408⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp120,hp150,hp164,hp208⟩:=bad
 exact Row.reject d.nn
  (Row.combine 128635992660224583069819497780707 hp208
  (Row.combine 66286384026722473125824895768955 hp164
  (Row.combine 110057684228252965793497271474687 hp150
  (Row.combine 233625075627304271811136915888678 hp120
  (Row.times 53860513654250429380027858091302700000000 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (row:293005855408<=1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAYZ
namespace uAYZ
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p120.ticket_ok rfl d hs h
 ·exact b.redeem p150.ticket_ok rfl d hs h
 ·exact b.redeem p164.ticket_ok rfl d hs h
 ·exact b.redeem p208.ticket_ok rfl d hs h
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
 (row:293005855408<=1000000*((f.WF:ℤ)-5242874)+2378381*(count f.k 0:ℤ)+1189100*(count f.k 1:ℤ)-1098466*(count f.k 3:ℤ)-78933*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact ugZ hq f window kcap hi n3 d red S P Az native gap
  (cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   plane ec tight42 upper ht row)
end uAYZ
end ProximityPrize.SubmissionBinaryLower
