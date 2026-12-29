import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.CrossMu63
import ProximityPrize.SubmissionBinaryLower.GatePlane41
import ProximityPrize.SubmissionBinaryLower.GateHighPeak72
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
open ueX
private theorem paySlice {u₀ u₁:I->K} {q:ℕ}
 {S E:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (exc:E.card<=2097152*(42*q))
 (ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q)):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 refine ⟨E,1,fun _=>S \ E,fun _=>0x52619e72dbac8000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];clear * - exc;omega
private theorem forcedCount {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 count f.k 3<=f.WF-5242874:=by
 rw[<- (ucg.ueQ d kcap).2.2.2,<- d.weight]
 have bound:=d.D.uA9K
 change d.D.n3+2*d.D.nt<=d.D.W_F+1-5242875 at bound
 clear * - bound;omega
theorem Family.gates (b:Family) (d:Domain b.pt) (savedCase:saved.eval b.pt<=0) :
 b.Paid\/flat.eval b.pt<=0/\peak.eval b.pt<=0:=by
 rcases b with ⟨u₀,u₁,q,hq,f,window,kcap,hi,vCap,den,red,S,P,Az,native,gap⟩
 dsimp only [Family.pt,Family.Paid] at d savedCase ⊢
 have lo:=window.lower
 have pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3:=by
  have ht:=d.ht
  dsimp only [saved,Row.eval] at savedCase
  dsimp only at ht
  omega
 have pCap' : count f.k 0+count f.k 1<=244600+2*count f.k 3:=by omega
 have card:(Finset.univ.filter fun i:I => f.k i=2/\i ∉ regular f).card=exceptionalCount f:=by
  let B:=Finset.univ.filter (fun i:I => f.k i=2)
  have he:=Finset.card_filter_add_card_filter_not (s:=B) (fun i => i∈regular f)
  have hr:B.filter (fun i => i∈regular f)=regular f:=by
   rw [Finset.filter_mem_eq_inter]
   exact Finset.inter_eq_right.mpr (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
  rw [hr] at he
  unfold B at he
  rw [Finset.filter_filter] at he
  unfold exceptionalCount count
  omega
 have ev:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+3*(three f).card<=285962:=by
  rw [card,show (three f).card=count f.k 3 from rfl]
  exact (show ∀ i j:ℕ,(i:ℤ)+3*j ≤ 285962->i+3*j ≤ 285962 by intros;omega) _ _ d.ec
 have hdegS (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.message,<- d.contact];unfold ubY.ubN.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1476740<=(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
  i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[<- d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=82300:=by have:=gap z hz;omega
 have hgap0 (z:K) (hz:z∈S):0<=G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[<- d.fitSet,<- d.weight,<- d.orders,gap_native]
  have h1:=d.D.uAZT
  have h2:=d.D.hWF_lo
  norm_num[wY] at h1 h2
  clear * - h1 h2;omega
 by_cases hasSeed:S.Nonempty
 case neg=>
  left
  have emp:=Finset.not_nonempty_iff_eq_empty.mp hasSeed
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=>i.elim0,?_,fun i=>i.elim0,?_⟩<;>simp[emp]
 obtain ⟨z,hz⟩:=hasSeed
 obtain ⟨dz⟩:=native z hz
 have vn:=forcedCount f kcap dz
 rcases uAZE.usB hq f lo hi window.height kcap vn pCap ev vCap S P Az
  hdegS hvanS hmanyS hagreeS hforcedS hgap0
  (fun z hz => (hgapS z hz).trans (by decide)) with paid|short
 ·obtain ⟨E,exc,ticket⟩:=paid
  exact Or.inl (paySlice exc ticket)
 rcases plane52.usB hq f lo hi window.height kcap vn pCap' ev vCap S P Az
  hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS short with paid|hplane52
 ·obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  left
  apply paySlice exc
  exact SliceTicket.lineOrder Q 10445 42915 (557155259*q) 46609548119 271260799
   (plane52.priceWitness q) (plane52.priced q hq) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
 rcases uAYt.usB hq f lo hi window.height kcap vn pCap' ev vCap S P Az
  hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS short with paid|huAYt
 ·obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  left
  apply paySlice exc
  exact SliceTicket.lineOrder Q 7483 37996 (477508359*q) 40241629219 316608099
   (uAYt.priceWitness q) (uAYt.priced q hq) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
 rw [card] at hplane52
 right
 dsimp only [flat,peak,Row.eval]
 constructor <;> omega
end Guard77
namespace Guard77
namespace p146
def plan:Plan:=⟨6254,2905,1366,1549,3,18512,627440935,32190532971,240797271,5936200000000000000,271192021663,17448,186911728⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![53789522,575991651997,4088005329,603970368376917910,8118048002063654358470,85580494558828583940,81616005974833,5938851324385],
  ![53759391,575534603238,4083785816,603491118545086926,8109759803566754989348,85472891315512578526,81513387415768,5930679533240],
  (91347565245,476800664057670,91322396285,476633491101200),
  (91347565245,476800664057670,91290284859,476406318607182),
  (91443963198,477482852336427,91354513520,476860736254190),
  (140650394930,860024546786950,140530153719,859051052239252),
  (148078999391,923266514437573,147913243160,921884997746130)⟩
private theorem readData:inputs plan=values:=
 readAll 6254 2905 1366 1549 3 18512 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,920,10730165590,192,143,428022,9457554592,(if q=1 then 20185623030 else 35643578739),0,0⟩,82300,
  ⟨100000000000000,238906956411703,119442761423257,-110482922280384,-7849224134837,34657298557,0,-29315789406171736795⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2905) (b:=2432099538) (c:=2904074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p146
namespace p190
def plan:Plan:=⟨6483,3063,1426,1579,2,19183,596684260,33602725935,253228747,5936200000000000000,307606519109,12260,136395572⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![58770184,653686061688,4791840156,685438772142647952,9562124468476950549608,104083399769271981062,99261770285128,7339900572580],
  ![58738750,653189582290,4787149172,684918176335392790,9552765984669438098330,103958918483438944962,99143055553040,7330321583252],
  (103144500958,560182142584590,103117633162,559995687339214),
  (103144500958,560182142584590,103082614240,559738292963011),
  (103214576989,560697337774646,103117633162,559995687339214),
  (159329527685,1014097638867350,159199003090,1012996931452286),
  (166097896703,1073878482306212,165918844734,1072330473483142)⟩
private theorem readData:inputs plan=values:=
 readAll 6483 3063 1426 1579 2 19183 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,967,10861467959,198,138,428027,9944721493,(if q=1 then 20804092300 else 36636936522),0,0⟩,82300,
  ⟨100000000000000,238453215463770,119216278115943,-110722005606582,-7986567239301,21628025428,0,-29259044603152057706⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=3063) (b:=2540077642) (c:=3062074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p190
namespace p218
def plan:Plan:=⟨6260,2938,1377,1521,2,18515,621912609,32355410775,242941247,5936200000000000000,275177808198,11760,126170107⟩
theorem valid:plan.Valid:=by
 constructor
 all_goals first | decide +kernel | (intro v e h;dsimp only [plan];omega)
private def values:Data:=
 ⟨![54409266,583607387118,4228883750,611956036033645098,8235038092138058691210,88616185426220958415,84511069541080,6213286909830],
  ![54379000,583146798936,4224567828,611473074852347136,8226667796986563143648,88505811366194655290,84405808522360,6204833458252],
  (92371015739,483700293917446,92345899306,483532510201070),
  (92371015739,483700293917446,92313436259,483302315514117),
  (92435978628,484161060774462,92345899306,483532510201070),
  (142661647253,875710457811337,142540338931,874724133761445),
  (148564400285,926006321205337,148398215527,924621325348974)⟩
private theorem readData:inputs plan=values:=
 readAll 6260 2938 1377 1521 2 18515 values (by decide +kernel)
def ticket:Quote:=
 ⟨plan,fun q => ⟨true,928,10785128448,192,142,428023,9541570550,(if q=1 then 20324601846 else 35879528706),0,0⟩,82300,
  ⟨100000000000000,238771023481509,119374798359861,-110754835318095,-7937094763718,22618440926,0,-29279702421451146016⟩⟩
theorem ticket_ok:Checked ticket:=by
 refine ⟨valid,rfl,rfl,?_,?_,?_⟩
 ·rintro q (rfl|rfl) <;> decide +kernel
 ·exact fun _ d hs => enough (p:=plan) (a:=2938) (b:=2453281608) (c:=2937074742) d hs (by decide +kernel)
 ·intro q hq
  change Corners plan (inputs plan) ticket.row q
  rw [readData]
  rcases hq with rfl|rfl <;> decide +kernel
end p218
end Guard77
namespace uAYV
open Guard77
def Win (x:Point):Prop:=
 0 < p146.ticket.row.eval x\/
 0 < p190.ticket.row.eval x\/
 0 < p218.ticket.row.eval x\/
 0 < flat.eval x
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩/\Win ⟨t,n₀,n₁,n₃,tau,E,0⟩
private def invoice:Row:=⟨-1000000,-2387812,-1193814,1107063,79247,0,0,292852799391⟩
private theorem select77 (x:Point) (d:Domain x)
 (h:invoice.eval x<=0):Win x:=by
 by_contra bad
 simp only [Win,not_or,not_and,not_lt] at bad
 obtain ⟨hp146,hp190,hp218,hflatplane52⟩:=bad
 exact Row.reject d.nn
  (Row.combine 4900541260801261577971789004158000000 hflatplane52
  (Row.combine 391353644969301370269242756703448411576 hp218
  (Row.combine 19422037405934533319565458313031337777 hp190
  (Row.combine 78195701833631271445467926432544158661 hp146
  (Row.times 48899036733094841081558821872690753094787861266 h))))) (by decide +kernel)
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:292852799391<=1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 have d:Domain ⟨t,n₀,n₁,n₃,tau,E,0⟩:=⟨⟨hz.trans ht,hn0,hn1,hv,hz,he,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 refine ⟨d,select77 _ d ?_⟩
 ·dsimp only [invoice,Row.eval]
  omega
end uAYV
namespace uAYV
open Guard77
private theorem dispatch77 (b:Family) (d:Domain b.pt) (w:Win b.pt):b.Paid:=by
 rcases b.base d with paid|hs
 ·exact paid
 rcases w with h|h|h|h
 ·exact b.redeem p146.ticket_ok rfl d hs h
 ·exact b.redeem p190.ticket_ok rfl d hs h
 ·exact b.redeem p218.ticket_ok rfl d hs h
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
 (row:292852799391<=1000000*((f.WF:ℤ)-5242874)+2387812*(count f.k 0:ℤ)+1193814*(count f.k 1:ℤ)-1107063*(count f.k 3:ℤ)-79247*(d.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 let b:Family:=⟨u₀,u₁,q,hq,f,window,kcap,hi,n3,d,red,S,P,Az,native,gap⟩
 have dom:Domain b.pt:=⟨⟨(Int.natCast_nonneg _).trans ht,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,le_rfl⟩,plane,ec,tight42,upper,ht⟩
 exact dispatch77 b dom (select77 _ dom (by dsimp only [b,Family.pt,invoice,Row.eval];omega))
end uAYV
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority:=high) "X" =>Polynomial.X
set_option maxHeartbeats 175000
variable {K:Type} [Field K] [CharP K 2]
def Bound (p:(BiPoly (Polynomial K))) (d:ℕ):Prop:=∀ j:ℕ,(X:(Polynomial K)[X])^(2*(j-d))∣p.coeff j
variable {p q:Polynomial (Polynomial (Polynomial K))} {d e:ℕ}
theorem Bound.mono (h:Bound p d) (le:d<=e):Bound p e:=by
 intro i
 exact dvd_trans (pow_dvd_pow _ (by omega:2*(i-e)<=2*(i-d))) (h i)
theorem simple (h:p.natDegree<=d):Bound p d:=by
 intro i
 by_cases le:i<=d
 ·simp[Nat.sub_eq_zero_of_le le]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree < i)]
 exact dvd_zero _
theorem Bound.product (u:Bound p d) (v:Bound q e):Bound (p*q) (d+e):=by
 intro j
 rw[coeff_mul]
 apply Finset.dvd_sum
 intro z hz
 have zz:=Finset.mem_antidiagonal.mp hz
 have a:=mul_dvd_mul (u z.1) (v z.2)
 rw[<-pow_add] at a
 exact dvd_trans (pow_dvd_pow _ (by omega)) a
theorem Bound.power (h:Bound p d) (i:ℕ):Bound (p^i) (d*i):=by
 induction i with
 | zero=>rw[pow_zero];apply simple;simp
 | succ i ih=>rw[pow_succ,Nat.mul_succ];exact ih.product h
theorem Bound.sum {ι:Type} {S:Finset ι} {p:ι->(BiPoly (Polynomial K))} (h:∀ i∈S,Bound (p i) d):
 Bound (∑i∈S,p i) d:=by
 intro j
 rw[udi]
 exact Finset.dvd_sum fun i hi=>h i hi j
theorem cap (x:K) (y:(Polynomial K)) (h:p.natDegree<=d):Bound (uiq x y p) d:=by
 apply simple
 unfold uiq
 simp only[RingHom.coe_comp,Function.comp_apply,coe_mapRingHom,coe_compRingHom]
 exact natDegree_map_le.trans (natDegree_comp_le.trans (by simpa using h))
theorem drop (x:K) (y:(Polynomial K)) (h:p.natDegree<=d+1)
 (top:(X:(Polynomial K)[X])^2∣(p.coeff (d+1)).comp (X+C (C x))):
 Bound (uiq x y p) d:=by
 classical
 rw[p.as_sum_range' (d+2) (by omega),map_sum]
 apply Bound.sum
 intro i hi
 rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,uA28,uAUi]
 rw[Finset.mem_range] at hi
 let Q:(BiPoly (Polynomial K)):=(X+C (C y))^i
 have bd:Q.natDegree<=i:=natDegree_pow_le.trans (by simp)
 intro j
 rw[coeff_C_mul]
 by_cases l:j<=d
 ·simp[Nat.sub_eq_zero_of_le l]
 by_cases m:j<=i
 ·have e:i=d+1:=by omega
  subst i
  rw[show 2*(j-d)=2 by omega]
  exact dvd_mul_of_dvd_left top _
 change _∣_*Q.coeff j
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree<j),mul_zero]
 exact dvd_zero _
theorem high (x:K) (y:(Polynomial K)) (F G:ContactPoly (Polynomial K)) (s J:ℕ)
 (a:Bound (uiq x y (F.coeff 0)) 4)
 (b:Bound (uiq x y (F.coeff 1)) 3)
 (hg:∀ j≤s,G.coeff j≠0->(G.coeff j).natDegree+j<=J):
 Bound (uiq x y (resultant F G 1 s)) (J+3*s):=by
 rw[unr,map_sum]
 apply Bound.sum
 intro i hi
 rw[map_mul,map_mul,map_pow,map_pow]
 rw[Finset.mem_range] at hi
 by_cases z:G.coeff i=0
 ·rw[z,map_zero,zero_mul,zero_mul];apply simple;simp
 have v:=hg i (by omega) z
 exact (((cap x y (le_refl (G.coeff i).natDegree)).product (a.power i)).product
  (b.power (s-i))).mono (by omega)
theorem qFs {p:(BiPoly (Polynomial K))} {J s i j:ℕ} (h:Bound p (J+3*s)) (hi:J+3*s+i<j):
 (p.coeff j).coeff (2*i)=0:=by
 have v:=h j
 rw[X_pow_dvd_iff] at v
 exact v (2*i) (by omega)
end ProximityPrize.SubmissionBinaryLower.uom
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority:=high) "X" =>Polynomial.X
set_option maxHeartbeats 250000
variable {K:Type} [Field K] [CharP K 2]
theorem qgu {R:Type} [CommRing R] (v:R[X]) (z:R)
 (h:v.eval z=0) (d:v.derivative.eval z=0):
 X^2∣v.comp (X+C z):=by
 let p:=v.comp (X+C z)
 have q:p.eval 0=0:=by simp[p,eval_comp,h]
 have t:p.derivative.eval 0=0:=by simp[p,derivative_comp,eval_comp,d]
 obtain ⟨a,ha⟩:X∣p:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact q
 change _∣p
 rw[ha,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at t
 rw[ha,sq]
 exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact t)
theorem uCSF (F:ContactPoly (Polynomial K)) (x:K) (y:Polynomial K)
 (ha:(F.coeff 0).natDegree<=5) (hb:(F.coeff 1).natDegree<=4)
 (inv:contactDeriv F=0)
 (z5:((F.coeff 0).coeff 5).eval (C x)=0)
 (z4:((F.coeff 1).coeff 4).eval (C x)=0):
 Bound (uiq x y (F.coeff 0)) 4/\Bound (uiq x y (F.coeff 1)) 3:=by
 have va:dXBi (F.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 0) inv
 have vb:dXBi (F.coeff 1)+(F.coeff 0).derivative=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 1) inv
 constructor
 ·apply drop x y ha
  apply qgu _ _ z5
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 5) va
  simp only[coeff_dXBi,coeff_zero] at e
  rw[e,eval_zero]
 ·apply drop x y hb
  apply qgu _ _ z4
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 4) vb
  simp only[coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at e
  have g:=congrArg (fun p:(Polynomial K)[X]=>p.eval (C x)) e
  simp only[eval_add,eval_mul,eval_zero,show 4+1=5 by rfl,z5,zero_mul,mul_zero,add_zero] at g
  exact g
end ProximityPrize.SubmissionBinaryLower.uom
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW ucV ubo
open scoped BigOperators
local notation (priority:=high) "X" =>Polynomial.X
set_option maxHeartbeats 450000
variable {K:Type} [Field K] [CharP K 2]
def uyh (m s i:ℕ):=2*m+s-2*i
abbrev xGv (m s b J:ℕ):=Σ i:Fin b,Fin (J+3*s+i-uyh m s i+1)
abbrev ws8 (m s b J cap:ℕ):=xGv m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def zJf (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
 (m b J cap:ℕ):Global K w W s q T→ₗ[K] (ws8 m s b J cap->K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (uyh m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem one_zero (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
 (hw:0< w) (hy:y.natDegree<=q) (hf:mixed q F<=H) (u:Global K w W s q T)
 (hu:zJf F x y m b J (T+s*H) u=0)
 (i j:ℕ) (hi:i< b) (low:2*m+s<=2*i+j) (high:j<=J+3*s+i):
 ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have hlow:uyh m s i<=j:=by unfold uyh;omega
 have hj:j-uyh m s i<J+3*s+i-uyh m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 ·have hz:=congrFun hu (⟨⟨⟨i,hi⟩,⟨j-uyh m s i,hj⟩⟩,⟨l,hl⟩⟩:ws8 m s b J (T+s*H))
  change (((phi F x y u).coeff (uyh m s i+(j-uyh m s i))).coeff (2*i)).coeff l=0 at hz
  simpa only [Nat.add_sub_of_le hlow,coeff_zero] using hz
 ·rw[coeff_zero]
  by_contra hn
  have hr:=uv9 F (source q T u) q H T s hf (unI hw u).2.2.2
  have hwgt:=ut7.uw4 _ x y q (T+s*H) hr hy (2*i) j l hn
  simp only[zero_mul,zero_add,one_mul] at hwgt
  omega
theorem count (m s b J cap:ℕ) (hm:2*m<=J+2*s) (hb:b<=m):
 Fintype.card (ws8 m s b J cap)=(b*(J+2*s-2*m+1)+3*(b*(b-1)/2))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 simp only [Fintype.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+3*s+i-uyh m s i+1)]
 rw [Finset.sum_congr rfl (g:=fun i=>J+2*s-2*m+1+3*i) (by
  intro i hi
  rw[Finset.mem_range] at hi
  unfold uyh
  omega)]
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,<-Finset.mul_sum,Finset.sum_range_id]
theorem tested (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
 (hw:0<w) (hy:y.natDegree<=q) (hf:mixed q F<=H) (u:Global K w W s q T)
 (hu:zJf F x y m b J (T+s*H) u=0)
 (ha:(F.coeff 0).natDegree<=5) (hb:(F.coeff 1).natDegree<=4)
 (inv:contactDeriv F=0)
 (z5:((F.coeff 0).coeff 5).eval (C x)=0)
 (z4:((F.coeff 1).coeff 4).eval (C x)=0)
 (hg:∀ j≤s,(source q T u).coeff j≠0->((source q T u).coeff j).natDegree+j<=J)
 (i j:ℕ) (hi:i<b) (low:2*m+s<=2*i+j):
 ((phi F x y u).coeff j).coeff (2*i)=0:=by
 by_cases small:j<=J+3*s+i
 ·exact one_zero F x y m b J H hw hy hf u hu i j hi low small
 obtain ⟨h1,h2⟩:=uCSF F x y ha hb inv z5 z4
 exact qFs (high x y F (source q T u) s J h1 h2 hg) (by omega)
end ProximityPrize.SubmissionBinaryLower.uom
namespace ProximityPrize.SubmissionBinaryLower.uADK
open Polynomial ubi ubw ucq
open ujb ucz ucK umH
open udC ueF ucV
open ul7 und
open scoped BigOperators
set_option maxHeartbeats 480000
variable {K:Type} [Field K] [CharP K 2]
noncomputable def wmx (F:ContactPoly (Polynomial K)) (x:K) (k:ℕ):=
 ((F.coeff 1).coeff (2*k)).eval (C x)
theorem one {w WF:ℕ} (hw:0< w) (x:K) (y:K[X]) (fc:KerDIdx w WF 1->K[X])
 (F:ContactPoly (Polynomial K)) (he:F=∑ e,cC (fc e)*ucS e.1)
 (hord:twOrdGE (localized x y fc) 1) (slope:F.natDegree=1) (dF:contactDeriv F=0)
 (hd4:(F.coeff 1).natDegree<=4) (cut:quartic F x=0):
 let p:=ordinateHom x y (F.coeff 1)
 p=monomial 2 (wmx F x 1):=by
 intro p
 have hf2:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have dz:dXBi (0:BiPoly (Polynomial K))=0:=by apply Polynomial.ext;intro j;simp[coeff_dXBi]
 have hf1:(F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K)=>g.coeff 2) dF
  simpa [uhv,hf2,dz] using h
 have dp:p.derivative=0:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
  rw[<-taylor_derivative,derivative_map,hf1,Polynomial.map_zero,map_zero]
 have h3:p.coeff 3=0:=by
  have hz:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 2) dp
  have three:(3:Polynomial K)=1:=by
   have two:(2:Polynomial K)=0:=CharTwo.two_eq_zero
   calc
    (3:Polynomial K)=2+1:=by norm_num
    _=_:=by rw[two,zero_add]
  have hcoef:p.coeff 3*((2:Polynomial K)+1)=0:=by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using hz
  rwa [CharTwo.two_eq_zero,zero_add,mul_one] at hcoef
 have hdeg:p.natDegree<=4:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree<=4
  rw[natDegree_taylor];exact natDegree_map_le.trans hd4
 have h4:p.coeff 4=0:=(top F x y hd4).trans cut
 have cap:p.natDegree<=2:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases show j=3\/j=4\/4<j by omega with rfl|rfl|hi
  ·exact h3
  ·exact h4
  exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi)
 have hz:p.coeff 0=0:=by
  have a:=uADv hw x y fc hord
  dsimp only[p];rw[uABU,he]
  exact a.2 0 0 (by decide)
 have h1:p.coeff 1=0:=by
  have b:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 0) dp
  simpa[coeff_derivative] using b
 have h2:p.coeff 2=wmx F x 1:=by
  let g:=evalXAt (F.coeff 1) x
  have gd:g.natDegree<=2:=by change (taylor y g).natDegree<=2 at cap;rwa[natDegree_taylor] at cap
  have c:g.coeff 2=wmx F x 1:=by simp[g,evalXAt,wmx]
  rw[<-c]
  change (taylor y g).coeff 2=g.coeff 2
  by_cases gg:g.natDegree=2
  ·rw[<-gg,coeff_taylor_natDegree,coeff_natDegree]
  have hlt:(taylor y g).natDegree<2:=by rw[natDegree_taylor];omega
  rw[coeff_eq_zero_of_natDegree_lt hlt,coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree<2)]
 apply Polynomial.ext
 intro j
 rw[coeff_monomial,Finsupp.single_apply]
 rcases show j=0\/j=1\/j=2\/2<j by omega with rfl|rfl|rfl|lt
 ·simpa using hz
 ·simpa using h1
 ·simpa using h2
 rw[if_neg (by omega:¬2=j)]
 exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt lt)
theorem either {w WF k:ℕ} (hw:0<w) (x:K) (y:K[X]) (fc:KerDIdx w WF 1->K[X])
 (F:ContactPoly (Polynomial K)) (he:F=∑ e,cC (fc e)*ucS e.1)
 (hord:twOrdGE (localized x y fc) k) (slope:F.natDegree=1) (dF:contactDeriv F=0)
 (hd4:(F.coeff 1).natDegree<=4) (tr:k=2\/k=1/\quartic F x=0):
 ordinateHom x y (F.coeff 1)=monomial (2*k) (wmx F x k):=by
 rcases tr with rfl|⟨rfl,z⟩
 ·change _=monomial 4 (quartic F x)
  rw[<-top F x y hd4]
  exact u9P.form hw x y fc F he hord slope dF hd4
 exact one hw x y fc F he hord slope dF hd4 z
theorem uCWs {q H:ℕ} (F:ContactPoly (Polynomial K)) (x:K) (k:ℕ) (hf:mixed q F<=H):
 (wmx F x k).natDegree<=H:=by
 unfold wmx
 apply uoN.uAGa ((F.coeff 1).coeff (2*k)) x H
 intro a;by_cases hz:((F.coeff 1).coeff (2*k)).coeff a=0
 ·simp[hz]
 ·have hi:=(ujW _ _ _).mp hf 1 (2*k) a hz;omega
theorem miss (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (z:K) (P:K[X]) (s b k:ℕ)
 (hF:F.natDegree<=1) (hG:G.natDegree<=s) (onF:evalContact (ubu F z) P=0)
 (quart:ordinateHom x y (F.coeff 1)=monomial (2*k) (wmx F x k))
 (retained:(wmx F x k).eval z≠0) (miss:P.eval x≠y.eval z)
 (hd:C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s):
 (Polynomial.X-C x)^(2*b)∣evalContact (ubu G z) P:=by
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 apply uA88 (ubu F z) (ubu G z) P x s b
  (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (uBPr F x y z P _ _ quart retained miss)
 obtain ⟨p,hp⟩:=hd
 refine ⟨φ p,?_⟩
 have he:=congrArg φ hp
 rw[map_mul,map_pow] at he
 have hj:φ (C ((Polynomial.X:(Polynomial K)[X])-C (C x)))=C (Polynomial.X-C x):=by simp[φ]
 rw[hj] at he
 change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
 exact (Polynomial.resultant_map_map F G 1 s φ).trans he
variable {I:Type*}
theorem nonzero (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k:ℕ)
 (reg:evalXAt (F.coeff 1) x≠0)
 (form:ordinateHom x y (F.coeff 1)=monomial (2*k) (wmx F x k)):
 wmx F x k≠0:=by
 intro hz
 rw[hz,monomial_zero_right] at form
 change taylor y (evalXAt (F.coeff 1) x)=0 at form
 exact reg ((taylor_eq_zero _ _).mp form)
theorem excluded (F:ContactPoly (Polynomial K)) (q H:ℕ) (height:mixed q F<=H)
 (x:I->K) (k:I->ℕ) (good:Finset I) (nonzero: ∀ i∈good,wmx F (x i) (k i)≠0):
 ∃ E:Finset K,E.card<=good.card*H/\∀ z∉E,∀ i∈good,(wmx F (x i) (k i)).eval z≠0:=by
 classical
 let E:=good.biUnion fun i=>(wmx F (x i) (k i)).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card<=∑ i∈good,(wmx F (x i) (k i)).roots.toFinset.card:=Finset.card_biUnion_le
   _<=∑ _i∈good,H:=by
    apply Finset.sum_le_sum;intro i _
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (uCWs F (x i) (k i) height))
   _=_:=by simp
 ·intro z hz i hi he
  apply hz;apply Finset.mem_biUnion.mpr
  exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (nonzero _ hi)).mpr he)⟩
end ProximityPrize.SubmissionBinaryLower.uADK
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW ucV ubo uda
open scoped BigOperators
set_option maxHeartbeats 700000
variable {K:Type} [Field K] [CharP K 2]
def Sites (k m s b J q cap:ℕ):Type:=
 match k with
 | 1 =>ws8 m s b J cap
 | _ =>TightTests m s b J q cap
instance (k m s b J q cap:ℕ):Fintype (Sites k m s b J q cap):=by
 match k with
 | 1 =>exact inferInstanceAs (Fintype (ws8 m s b J cap))
 | 0 | _+2 =>exact inferInstanceAs (Fintype (TightTests m s b J q cap))
theorem qh7 (m s b J q cap:ℕ):
 Fintype.card (Sites 1 m s b J q cap)=Fintype.card (ws8 m s b J cap):=by
 rfl
theorem qj1 (m s b J q cap:ℕ):
 Fintype.card (Sites 2 m s b J q cap)=Fintype.card (TightTests m s b J q cap):=by
 rfl
variable {w W s q T:ℕ}
noncomputable def qai (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
 (k m b J cap:ℕ):Global K w W s q T→ₗ[K] (Sites k m s b J q cap->K):=by
 match k with
 | 1 =>exact zJf F x y m b J cap
 | 0 | _+2 =>exact uACT F x y m b J cap
theorem qPA (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k m b J H:ℕ)
 (hw:0<w) (hy:y.natDegree<=q) (hf:mixed q F<=H) (u:Global K w W s q T)
 (hu:qai F x y k m b J (T+s*H) u=0)
 (ha:(F.coeff 0).natDegree<=5) (hb:(F.coeff 1).natDegree<=4)
 (inv:contactDeriv F=0)
 (kt:k=2\/k=1/\((F.coeff 0).coeff 5).eval (C x)=0/\und.quartic F x=0)
 (hg:∀ j≤s,(source q T u).coeff j≠0->((source q T u).coeff j).natDegree+j<=J)
 (i j:ℕ) (hi:i<b) (low:resultantOrder m k s<=2*i+j) (high:j<=J+4*s):
 ((phi F x y u).coeff j).coeff (2*i)=0:=by
 rcases kt with rfl|⟨rfl,z5,z4⟩
 ·exact uAms F x y m b J H hw hy hf u hu i j hi (by simpa [resultantOrder,mul_comm s 3] using low) high
 ·exact tested F x y m b J H hw hy hf u hu ha hb inv z5 z4 hg i j hi (by simpa [resultantOrder] using low)
end ProximityPrize.SubmissionBinaryLower.uom
end
section
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
open uAYL
theorem uDzU {s m M k J r q T T1:ℕ} (hr:1<=r)
 (f:LP) (hk:twOrdGE f k) (he:∃a b,a+b=k/\twCoeff f a b≠0)
 (hf:r<s->f.coeff 0≠0/\∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
 (v:Pick m (M-k) (s-1) r (J-5) q T->K)
 (hc:twOrdGE (0-f*zwa (wqs v)) M/\
  ∀ _:r<s,∀i,i<=J->Bounds ((0-f*zwa (wqs v)).coeff i) (r+2*i) J T1):v=0:=by
 let c:=decode (localWidth q T) (wqs v)
 have hprod:=uxQ (u3K (A:=Polynomial K) M) hc.1
 rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
 have hz:twOrdGE (multiplier c) (M-k):=by
  by_cases le:k<=M
  ·by_contra hn
   have bad:=uAGt hk he hn
   rw [Nat.add_sub_cancel' le] at bad
   exact bad hprod
  ·rw [show M-k=0 by omega]
   exact unY _
 apply uCOA
 refine uBUp (J:=J-5) hr c (uAhN v) hz ?_
 intro i hi
 by_cases h:r<s
 ·refine uDa9 (hf h).1 (hf h).2 i ?_
  intro j hj
  have b:=hc.2 h j (by omega)
  have hzero:Bounds (0:Fibre K) (r+2*j) J T1:=(in_box _ _ _ _).mp (Submodule.zero_mem _)
  have cb:=hzero.sub b
  rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at cb
  exact cb.slope
 ·have bv:Series (multiplier c) r (J-5) T:=by
   apply uAi9
   intro j hn
   have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
   have bd:=u0F (fun e:LocalBasisIdx m (s-1) =>q*localWeight e.1)
    T (wqs v) j hn
   exact ⟨by omega,(uAhN v j hn).2,(Nat.le_add_right _ _).trans bd⟩
  exact (bv i).slope
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m<=n) (i:LocalBasisIdx m s):LocalBasisIdx n s:=
 ⟨i.1,by
  obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
  exact (ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩
def zn6 (h:m<=n) (v:Seeds n s q T->K):Seeds m s q T->K:=
 fun a=>v ⟨emb h a.1,a.2⟩
theorem trim (h:m<=n) (v:Seeds n s q T->K):
 twOrdGE (zwa v-zwa (zn6 h v)) m:=by
 let a:=decode (localWidth q T) v
 let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
 let f (i:LocalBasisIdx n s):LP:=locC (a i)*udE i.1
 have sub:zwa (zn6 h v)=∑i∈B,f i:=by
  change multiplier (decode (localWidth q T) (zn6 h v))=_
  unfold multiplier
  apply Finset.sum_bij (fun i _=>emb h i)
  ·intro i _
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
  ·intro i _ j _ he
   exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s =>x.val) he)
  ·intro i hi
   obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
   have mem:i.1∈uvv m s:=
    (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
   exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
  ·intro i _
   rfl
 rw[sub]
 let c (i:LocalBasisIdx n s):K[X]:=if depth i.1<m then 0 else a i
 have eq:zwa v - ∑i∈B,f i=multiplier c:=by
  change (∑i,f i)-∑i∈B,f i=_
  unfold B multiplier
  rw [Finset.sum_filter,<-Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:depth i.1<m<;>simp [c,f,hi,locC]
 rw[eq]
 exact uBAF c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))
theorem uDyq {M k:ℕ} (h:M<=n) (v:Seeds (n-k) s q T->K)
 (G F:LP) (ho:twOrdGE F k) (hp:twOrdGE (G-F*zwa v) M):
 twOrdGE (G-F*zwa (zn6 (Nat.sub_le_sub_right h k) v)) M:=by
 have hm:=u1J (show M<=k+(M-k) by omega)
  (ulc ho (trim (Nat.sub_le_sub_right h k) v))
 have hc:=uwI hp hm
 rw [mul_sub,sub_add_sub_cancel] at hc
 exact hc
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
open uia
open scoped Classical
theorem uBPQ {K:Type} [Field K] {w W s J:ℕ}
 (hw:0<w) (c:KerDIdx w W s->K[X])
 (hc:totalDegree (∑e,cC (c e)*ucS e.1)<=J):
 ∀e,c e≠0->uck.grade e.1<=J:=by
 intro e hn
 by_contra h
 unfold uck.grade at h
 have he:=upw.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
 apply hn
 rw[<-coord_sum hw c e]
 simp only[coord,he,coeff_zero]
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.udj
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
def cf (g:P) (r y:ℕ):B:=(g.coeff r).coeff y
def head (f:P):B:=cf f 0 5
def qmK (g:P) (n:ℕ):P:=
 ∑ r∈ g.support,monomial r (monomial n (cf g r (n+5)))
def step (f g:P) (n:ℕ):P:=
 C (C (head f))*g+f*qmK g n
def reduce (f:P):ℕ->P->P
 | 0,g=>g
 | n+1,g=>reduce f n (step f g n)
def Cap (g:P) (d:ℕ):Prop:=∀r y,d<y->cf g r y=0
structure Five (f:P):Prop where
 inv:contactDeriv f=0
 sl:f.natDegree<=1
 top:head f≠0
 first:Cap f 5
 last:(f.coeff 1).natDegree<=4
variable {f g:P} {n r y:ℕ}
theorem qBd (g:P) (n r:ℕ):(qmK g n).coeff r=monomial n (cf g r (n+5)):=by
 unfold qmK
 rw[finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[coeff_monomial,Finsupp.single_eq_same]
 ·intro j _ h
  rw[coeff_monomial,Finsupp.single_eq_of_ne h.symm]
 ·intro h
  have z:=notMem_support_iff.mp h
  simp[cf,z]
theorem qyM (F U:P) (sl:F.natDegree<=1) (r:ℕ):
 (F*U).coeff r=F.coeff 0*U.coeff r+(if r=0 then 0 else F.coeff 1*U.coeff (r-1)):=by
 have d:F=C (F.coeff 0)+monomial 1 (F.coeff 1):=by
  apply Polynomial.ext;intro i
  rw[coeff_add,coeff_C,coeff_monomial,Finsupp.single_apply]
  by_cases e:i=0
  ·simp [e]
  by_cases o:i=1
  ·simp[o]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[e,o,Ne.symm o]
 conv_lhs =>rw[d,add_mul,coeff_add,coeff_C_mul]
 cases r with
 | zero =>simp [coeff_mul,coeff_monomial]
 | succ r=>rw[coeff_monomial_mul];simp
theorem small {R:Type} [CommRing R] {n y:ℕ} (h:y<n) (G:R[X]) (a:R):
 (G*monomial n a).coeff y=0:=by
 rw[coeff_mul];apply Finset.sum_eq_zero
 intro i hi
 rw[coeff_monomial,Finsupp.single_eq_of_ne,mul_zero]
 have u:=Finset.mem_antidiagonal.mp hi;omega
theorem zmK {f:P} (hf:Five f) (g:P) (n r y:ℕ):
 cf (step f g n) r y=head f*cf g r y+
  (if y<n then 0 else cf f 0 (y-n)*cf g r (n+5)+
   (if r=0 then 0 else cf f 1 (y-n)*cf g (r-1) (n+5))):=by
 unfold cf step
 rw[coeff_add,coeff_C_mul,qyM f _ hf.sl,coeff_add,coeff_C_mul,qBd]
 by_cases hr:r=0
 ·rw[if_pos hr,add_zero,if_pos hr,add_zero]
  by_cases h:y<n
  ·rw[if_pos h,small h]
  rw[if_neg h]
  conv_lhs =>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial]
  rfl
 ·rw[if_neg hr,if_neg hr,qBd,coeff_add]
  by_cases h:y<n
  ·rw[if_pos h,small h,small h,zero_add]
  rw[if_neg h]
  conv_lhs =>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial,coeff_mul_monomial]
  rfl
theorem xIB {f g:P} (hf:Five f) (hg:Cap g (n+5)):Cap (step f g n) (n+4):=by
 intro r y h
 rw[zmK hf,if_neg (by omega)]
 have u:cf f 1 (y-n)=0:=coeff_eq_zero_of_natDegree_lt (hf.last.trans_lt (by omega))
 simp only[u,zero_mul,ite_self,add_zero]
 rcases eq_or_lt_of_le (show n+5<=y by omega) with e|e
 ·subst y;rw[show n+5-n=5 by omega];exact CharTwo.add_self_eq_zero _
 rw[hg r y e,hf.first 0 (y-n) (by omega),mul_zero,zero_mul,add_zero]
theorem zSC {f g:P} (hf:Five f) (hg:Cap g (n+4)):Cap (reduce f n g) 4:=by
 induction n generalizing g with
 | zero=>exact hg
 | succ n ih=>exact ih (xIB hf hg)
theorem zVz (f g:P) (n:ℕ):
 f∣reduce f n g+(C (C (head f)))^n*g:=by
 induction n generalizing g with
 | zero=>rw[reduce,pow_zero,one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _
 | succ n ih=>
  obtain ⟨h,hh⟩:=ih (step f g n)
  refine ⟨h+C (C (head f))^n*qmK g n,?_⟩
  rw[reduce,mul_add,<-hh,step,pow_succ]
  linear_combination -(f*C (C (head f))^n*qmK g n)*CharTwo.two_eq_zero (R:=P)
theorem xAo {f:P} (hf:Five f):derivative (head f)=0:=by
 have h:=congrArg (fun p:P=>(p.coeff 0).coeff 5) hf.inv
 simpa [uhv,coeff_dXBi,head,cf] using h
theorem xaf {p:B} (hp:derivative p=0):
 contactDeriv (C (C p):P)=0:=by
 apply Polynomial.ext;intro r
 apply Polynomial.ext;intro y
 rw[uhv,coeff_add,coeff_dXBi]
 by_cases e:r=0<;>by_cases d:y=0<;>by_cases t:r-1=0<;>simp [coeff_C,hp,e,d,t]
theorem jrO {g:P} (hg:Cap g 4):Cap (contactDeriv g) 4:=by
 intro r y hy
 unfold cf
 rw[uhv,coeff_add,coeff_dXBi]
 have u:=hg r y hy
 have t:=hg (r-1) (y+1) (by omega)
 unfold cf at u t
 split<;>simp [u,coeff_derivative,t]
theorem unique {f g:P} (hf:Five f) (h:f∣g) (hg:Cap g 4):g=0:=by
 obtain ⟨u,rfl⟩:=h
 suffices u=0 by rw[this,mul_zero]
 have hl:5<=(f.coeff 0).natDegree:=le_natDegree_of_ne_zero hf.top
 have step: ∀r,(f*u).coeff r=f.coeff 0*u.coeff r->u.coeff r=0:=by
  intro r eq
  by_contra hn
  have hle:((f*u).coeff r).natDegree<=4:=natDegree_le_iff_coeff_eq_zero.mpr (hg r)
  rw[eq,natDegree_mul (ne_zero_of_natDegree_gt (show 0<(f.coeff 0).natDegree by omega)) hn] at hle
  omega
 apply Polynomial.ext;intro r;rw[coeff_zero]
 apply step
 rw[qyM f u hf.sl]
 suffices ∀i,u.coeff i=0 by simp[this]
 intro i
 induction i with
 | zero=>apply step;simp[qyM f u hf.sl]
 | succ i ih=>apply step;simp[qyM f u hf.sl,ih]
theorem qHx {f g:P} {n:ℕ} (hf:Five f) (hg:Cap g (n+4)) (ih:contactDeriv g=0):
 contactDeriv (reduce f n g)=0:=by
 apply unique hf _ (jrO (zSC hf hg))
 have ip:contactDeriv (C (C (head f))^n*g)=0:=by
  clear hg
  induction n with
  | zero=>simpa using ih
  | succ n hh=>rw[pow_succ',mul_assoc,urS,hh,xaf (xAo hf),zero_mul,mul_zero,add_zero]
 obtain ⟨a,ha⟩:=zVz f g n
 apply_fun contactDeriv at ha
 rw[u37,ip,add_zero,urS,hf.inv,zero_mul,zero_add] at ha
 exact ⟨_,ha⟩
theorem xSx {g h:P} (e:∀r y,cf g r y=cf h r y):g=h:=by
 apply Polynomial.ext;intro r;apply Polynomial.ext;intro y;exact e r y
def FPT (f:P) (hf:Five f) (n:ℕ):P→ₗ[K]P where
 toFun:=reduce f n
 map_add':=by
  intro g h
  induction n generalizing g h with
  | zero=>rfl
  | succ n ih=>
   have e:step f (g+h) n=step f g n+step f h n:=by
    apply xSx;intro r y
    change _=((step f g n+step f h n).coeff r).coeff y
    rw[coeff_add,coeff_add,zmK hf]
    change _=cf (step _ _ _) r y+cf (step _ _ _) r y
    rw[zmK hf,zmK hf]
    unfold cf
    simp only[coeff_add]
    split_ifs<;>ring
   rw[reduce,e,ih];rfl
 map_smul':=by
  intro a g
  simp only[RingHom.id_apply]
  induction n generalizing g with
  | zero=>rfl
  | succ n ih=>
   have e:step f (a • g) n=a • step f g n:=by
    apply xSx;intro r y
    have sm (p:P) (r y:ℕ):cf (a • p) r y=a • cf p r y:=by simp [cf]
    rw[sm,zmK hf,zmK hf]
    simp only[sm,mul_smul_comm,smul_add]
    split_ifs<;>simp
   rw[reduce,e,ih];rfl
theorem high {f g:P} {h:B} {s:ℕ} (hf:Five f) (div:∀y,h∣cf f 1 y)
 (hs:g.natDegree<=s) (n r y:ℕ):
 h^(r-s)∣cf (reduce f n g) r y:=by
 have ih:∀ (n:ℕ) (g:P),(∀ r y,h^(r-s)∣cf g r y)->∀r y,h^(r-s)∣cf (reduce f n g) r y:=by
  intro n
  induction n with
  | zero=>exact fun g hg=>hg
  | succ n ih=>
   intro g hg
   rw[reduce];apply ih;intro r y
   by_cases e:r<=s
   ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
   rw[zmK hf]
   refine dvd_add (dvd_mul_of_dvd_right (hg r y) _) ?_
   split
   ·exact dvd_zero _
   rw[if_neg (by omega)]
   refine dvd_add (dvd_mul_of_dvd_right (hg _ _) _) ?_
   rw[show r-s=(r-1-s)+1 by omega,pow_succ']
   exact mul_dvd_mul (div _) (hg _ _)
 apply ih
 intro r y
 obtain e|e:=le_or_gt r s
 ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
 simp [cf,coeff_eq_zero_of_natDegree_lt (hs.trans_lt e)]
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
def Box (a:B) (j w L N:ℕ):Prop:=∀ i,a.coeff i≠0->i+j*w<=L/\(a.coeff i).natDegree<=N
def Fits (f:P) (w L N:ℕ):Prop:=∀r y,Box (cf f r y) y w L N
theorem qbY {f:P} {w L q N:ℕ} (hw:wdeg w f<=L) (hm:mixed q f<=N):Fits f w L N:=by
 intro r y i hi
 exact ⟨(Nat.le_add_right _ _).trans ((ug4 ..).mp hw r y i hi),
  (Nat.le_add_right _ _).trans ((ujW ..).mp hm r y i hi)⟩
theorem Box.sum {a b:B} {j w L N:ℕ} (p:Box a j w L N) (q:Box b j w L N):
 Box (a+b) j w L N:=by
 intro i hi;rw[coeff_add] at hi ⊢
 by_cases ha:a.coeff i=0
 ·rw[ha,zero_add] at hi ⊢;exact q i hi
 by_cases hb:b.coeff i=0
 ·rw[hb,add_zero] at hi ⊢;exact p i hi
 exact ⟨(p i ha).1,natDegree_add_le_of_degree_le (p i ha).2 (q i hb).2⟩
theorem Box.zero (j w L N:ℕ):Box (0:B) j w L N:=by simp[Box]
theorem Box.mul {a b:B} {j k l w D L H N:ℕ}
 (p:Box a j w (D+5*w) H) (q:Box b k w L N) (h:j+k=l+5):
 Box (a*b) l w (L+D) (N+H):=by
 intro i hi;rw[coeff_mul] at hi ⊢
 have pt (t:ℕ×ℕ) (ht:t∈Finset.antidiagonal i) (hn:a.coeff t.1*b.coeff t.2≠0):
  i+l*w<=L+D/\(a.coeff t.1*b.coeff t.2).natDegree<=N+H:=by
  obtain ⟨pa,qa⟩:=p t.1 (left_ne_zero_of_mul hn)
  obtain ⟨pb,qb⟩:=q t.2 (right_ne_zero_of_mul hn)
  have e:=Finset.mem_antidiagonal.mp ht
  have t:=congrArg (· * w) h;rw[add_mul,add_mul] at t
  exact ⟨by omega,natDegree_mul_le.trans (by omega)⟩
 constructor
 ·obtain ⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
  exact (pt t ht hn).1
 ·apply natDegree_sum_le_of_forall_le
  intro t ht
  by_cases h:a.coeff t.1*b.coeff t.2=0
  ·rw[h,natDegree_zero];omega
  exact (pt t ht h).2
theorem xle {f g:P} {n w D L H N:ℕ} (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L N):
 Fits (step f g n) w (L+D) (N+H):=by
 intro r y;rw[zmK hf]
 refine ((hp 0 5).mul (hq r y) (by omega)).sum ?_
 split
 ·exact Box.zero (K:=K) _ _ _ _
 rename_i h
 refine ((hp 0 (y-n)).mul (hq r (n+5)) (by omega)).sum ?_
 split
 ·exact Box.zero (K:=K) _ _ _ _
 exact (hp 1 (y-n)).mul (hq (r-1) (n+5)) (by omega)
theorem xKP {f g:P} {w D L H N:ℕ} (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L N) (n:ℕ):
 Fits (reduce f n g) w (L+n*D) (N+n*H):=by
 induction n generalizing g L N with
 | zero=>simpa [reduce] using hq
 | succ n ih=>
  rw[reduce,add_mul,add_mul,one_mul,one_mul,add_comm (n*D),add_comm (n*H),<-add_assoc,<-add_assoc]
  exact ih (xle hf hp hq)
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
abbrev Rect (K:Type) (M N:ℕ):=Fin M->Fin N->K
def scan (M N:ℕ):B→ₗ[K]Rect K M N where
 toFun:=fun p i j=>(p.coeff (2*i.val)).coeff j.val
 map_add':=by intros;ext;simp
 map_smul':=by intros;ext;simp
def wlC (M N:ℕ):Rect K M N→ₗ[K]B where
 toFun:=fun v=>∑ i:Fin M,monomial (2*i.val) (((degreeLTEquiv K N).symm (v i)).val)
 map_add':=by intros;simp[Finset.sum_add_distrib]
 map_smul':=by intros;simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Submodule.coe_smul_of_tower,Finset.smul_sum,smul_monomial]
theorem uAr2 {M N:ℕ} (v:Rect K M N) (i:Fin M):
 (wlC M N v).coeff (2*i.val)=((degreeLTEquiv K N).symm (v i)).val:=by
 simp only[wlC,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 rw[Finset.sum_eq_single i,coeff_monomial_same]
 ·intro j _ ji;rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
 simp
theorem qzN {M N:ℕ} (v:Rect K M N) (k:ℕ) (h:∀ i:Fin M,k≠2*i.val):
 (wlC M N v).coeff k=0:=by
 simp only[wlC,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 apply Finset.sum_eq_zero;intro i _
 rw[coeff_monomial,Finsupp.single_eq_of_ne (h i)]
theorem qRq {M N:ℕ} (v:Rect K M N):scan M N (wlC M N v)=v:=by
 ext i j
 change ((wlC M N v).coeff (2*i.val)).coeff j.val=_
 rw[uAr2]
 exact congrFun ((degreeLTEquiv K N).apply_symm_apply (v i)) j
theorem uAc3 {M N:ℕ} (v:Rect K M N):derivative (wlC M N v)=0:=by
 apply Polynomial.ext;intro k
 rw[coeff_derivative,coeff_zero]
 by_cases e:∃i:Fin M,k+1=2*i.val
 ·obtain ⟨i,hi⟩:=e;rw[<-Nat.cast_add_one,hi,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,mul_zero]
 rw[qzN v _ (not_exists.mp e),zero_mul]
theorem xoE {M N:ℕ} (v:Rect K M N) (i:ℕ) (hi:(wlC M N v).coeff i≠0):
 i<2*M/\((wlC M N v).coeff i).natDegree<N:=by
 obtain ⟨j,rfl⟩:∃j:Fin M,i=2*j.val:=by
  by_contra! e;exact hi (qzN v _ e)
 rw[uAr2] at hi ⊢
 exact ⟨by omega,(natDegree_lt_iff_degree_lt hi).mpr (mem_degreeLT.mp ((degreeLTEquiv K N).symm (v j)).property)⟩
theorem qDf {p q:B} {M N:ℕ}
 (hp:∀i,p.coeff i≠0->i<2*M/\(p.coeff i).natDegree<N)
 (hq:∀i,q.coeff i≠0->i<2*M/\(q.coeff i).natDegree<N)
 (s:scan M N p=scan M N q) (dp:derivative p=0) (dq:derivative q=0):p=q:=by
 apply Polynomial.ext;intro i
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[<-two_mul]
  apply Polynomial.ext;intro j
  by_cases e:i<M/\j<N
  ·exact congrFun (congrFun s ⟨i,e.1⟩) ⟨j,e.2⟩
  have u (p:B) (h:∀k,p.coeff k≠0->k<2*M/\(p.coeff k).natDegree<N):
   (p.coeff (2*i)).coeff j=0:=by
   by_contra hn
   have g:=le_natDegree_of_ne_zero hn
   have l:=h (2*i) (by intro he;rw[he,coeff_zero] at hn;exact hn rfl)
   omega
  rw[u p hp,u q hq]
 ·have u (p:B) (h:derivative p=0):p.coeff (2*i+1)=0:=by
   have t:=coeff_derivative p (2*i)
   rw[h,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,mul_one] at t
   exact t.symm
  rw[u p dp,u q dq]
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
def peak (h:B) (H:ℕ):Prop:=∀i,(h.coeff i).natDegree<=H
theorem peak.pow {h:B} {H:ℕ} (hh:peak h H) (n:ℕ):peak (h^n) (n*H):=by
 induction n with
 | zero=>intro i;simp [coeff_one];split<;>simp
 | succ n ih=>
  intro i;rw[pow_succ,add_mul,one_mul,coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun t _=>natDegree_mul_le.trans (Nat.add_le_add (ih t.1) (hh t.2))
def inside (h:B) (b M N H:ℕ):Rect K (M-b*h.natDegree) (N-2*b*H)→ₗ[K] Rect K M N where
 toFun:=fun v=>scan M N (h^(2*b)*wlC _ _ v)
 map_add':=by intros;simp[mul_add]
 map_smul':=by intros;simp[mul_smul_comm]
theorem zWV (h:B) (b:ℕ):derivative (h^(2*b))=0:=by
 rw[derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero];simp
theorem zAe {h:B} {H:ℕ} (hh:peak h H) (b M N:ℕ)
 (v:Rect K (M-b*h.natDegree) (N-2*b*H)) (i:ℕ)
 (hi:(h^(2*b)*wlC _ _ v).coeff i≠0):
 i<2*M/\((h^(2*b)*wlC _ _ v).coeff i).natDegree<N:=by
 rw[coeff_mul] at hi ⊢
 have u (t:ℕ×ℕ) (ht:t∈Finset.antidiagonal i)
  (hn:(h^(2*b)).coeff t.1*(wlC _ _ v).coeff t.2≠0):
   i<2*M/\((h^(2*b)).coeff t.1*(wlC _ _ v).coeff t.2).natDegree<N:=by
  obtain ⟨a,c⟩:=xoE v t.2 (right_ne_zero_of_mul hn)
  have d:=le_natDegree_of_ne_zero (left_ne_zero_of_mul hn)
  rw[natDegree_pow,mul_assoc] at d
  have e:=Finset.mem_antidiagonal.mp ht
  have f:=hh.pow (2*b) t.1
  exact ⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
 obtain ⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
 have t0:=u t ht hn
 refine ⟨t0.1,lt_of_le_of_lt (b:=N-1) ?_ (by omega)⟩
 apply natDegree_sum_le_of_forall_le
 intro x hx
 by_cases d:(h^(2*b)).coeff x.1*(wlC _ _ v).coeff x.2=0
 ·rw[d,natDegree_zero];omega
 have:=u x hx d;omega
theorem qFJ {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (b M N:ℕ):
 Function.Injective (inside h b M N H):=by
 intro u v he
 have eq:=qDf (zAe hh b M N u) (zAe hh b M N v) he
  (by rw[derivative_mul,uAc3,zWV];simp) (by rw[derivative_mul,uAc3,zWV];simp)
 have eq':=mul_left_cancel₀ (pow_ne_zero _ hn) eq
 simpa only[qRq] using congrArg (scan (M-b*h.natDegree) (N-2*b*H)) eq'
abbrev Tests (h:B) (b M N H:ℕ):=Rect K M N ⧸ LinearMap.range (inside h b M N H)
def test (h:B) (b M N H:ℕ):B→ₗ[K]Tests h b M N H:=
 (LinearMap.range (inside h b M N H)).mkQ.comp (scan M N)
theorem qWd {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (b M N:ℕ):
 Module.finrank K (Tests h b M N H)<=b*h.natDegree*N+M*(2*b*H):=by
 have e:=Submodule.finrank_quotient_add_finrank (LinearMap.range (inside h b M N H))
 rw[LinearMap.finrank_range_of_inj (qFJ hh hn b M N)] at e
 have fd (u v:ℕ):Module.finrank K (Rect K u v)=u*v:=by simp[Rect,Module.finrank_pi,Module.finrank_pi_fintype]
 rw[fd,fd] at e
 have u:=Nat.mul_le_mul_right N (show M<=(M-b*h.natDegree)+b*h.natDegree by omega)
 have v:=Nat.mul_le_mul_left (M-b*h.natDegree) (show N<=N-2*b*H+2*b*H by omega)
 have l:=Nat.mul_le_mul_right (2*b*H) (Nat.sub_le M (b*h.natDegree))
 rw[add_mul] at u
 rw[Nat.mul_add] at v
 unfold Tests;omega
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
def strip (p:B):B:=p+X*derivative p
theorem uAat (p:B) (i:ℕ):
 (strip p).coeff i=p.coeff i*(1+i):=by
 cases i with
 | zero=>simp[strip]
 | succ i=>rw[strip,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_add_one,mul_add _ (1:A),mul_one]
theorem dstrip (p:B):derivative (strip p)=0:=by
 apply Polynomial.ext;intro i
 rw[coeff_derivative,coeff_zero,uAat,Nat.cast_add_one]
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[Nat.cast_add,(CharTwo.add_self_eq_zero (R:=A)),zero_add,(CharTwo.add_self_eq_zero (R:=A)),mul_zero,zero_mul]
 ·rw[Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,
   CharTwo.add_self_eq_zero,mul_zero]
theorem qJO (p:B) (M N:ℕ):scan M N (strip p)=scan M N p:=by
 ext i j
 change ((strip p).coeff (2*i.val)).coeff j.val=(p.coeff (2*i.val)).coeff j.val
 rw[uAat,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,add_zero,mul_one]
theorem force {p h:B} {M N H b j w L T:ℕ}
 (hp:Box p j w L T) (lx:L<2*M) (tz:T<N)
 (hh:peak h H) (hit:test h b M N H p=0) (pd:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 have e:scan M N p∈LinearMap.range (inside h b M N H):=(Submodule.Quotient.mk_eq_zero _).mp hit
 obtain ⟨v,vh⟩:=e
 have eq:strip p=h^(2*b)*wlC _ _ v:=by
  apply qDf _ (zAe hh b M N v) _ (dstrip p)
  ·rw[derivative_mul,zWV,uAc3];simp
  ·intro i hi
   rw[uAat] at hi ⊢
   obtain ⟨x,y⟩:=hp i (left_ne_zero_of_mul hi)
   have z:(1+(i:A)).natDegree=0:=by
    rw[<-map_natCast C,<-map_one C,<-map_add,natDegree_C]
   exact ⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
  ·rw[qJO];exact vh.symm
 exact (dvd_add_left (dvd_mul_of_dvd_right pd X)).mp (show h^(2*b)∣strip p from ⟨_,eq⟩)
def xC5 (r y:ℕ):P→ₗ[K]B where
 toFun:=fun g=>cf g r y
 map_add':=by intros;simp[cf]
 map_smul':=by intros;simp[cf]
abbrev Batch (h:B) (s b M N H:ℕ):=Fin (s+2*b)->Fin 5->Tests h b M N H
def batch (h:B) (s b M N H:ℕ):P→ₗ[K]Batch h s b M N H:=
 LinearMap.pi (fun i=>LinearMap.pi (fun j=>(test h b M N H).comp (xC5 i.val j.val)))
theorem zCq {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)<=(s+2*b)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 simp only [Batch,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,<-mul_assoc]
 simpa only [<-mul_assoc] using Nat.mul_le_mul_left ((s+2*b)*5) (qWd hh hn b M N)
theorem qjI {f g:P} {h:B} {H w D L T s b n M N:ℕ}
 (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L T)
 (hh:peak h H) (div:∀y,h∣cf f 1 y) (hs:g.natDegree<=s)
 (hg:Cap g (n+4)) (inv:contactDeriv g=0) (lx:L+n*D<2*M) (tz:T+n*H<N)
 (hit:batch h s b M N H (reduce f n g)=0):
 ∀r y,h^(2*b)∣cf (reduce f n g) r y:=by
 let p:=reduce f n g
 have dc:=qHx hf hg inv
 intro r
 induction r using Nat.strong_induction_on with
 | ind r ih=>
  intro y
  by_cases rh:s+2*b<=r
  ·exact (pow_dvd_pow h (show 2*b<=r-s by omega)).trans (high hf div hs n r y)
  by_cases yh:4<y
  ·rw[zSC hf hg _ _ yh];exact dvd_zero _
  have e:test h b M N H (cf p r y)=0:=congrFun (congrFun hit ⟨r,by omega⟩) ⟨y,by omega⟩
  refine force (xKP hf hp hq n _ _) lx tz hh e ?_
  have ee:=congrArg (fun q:P=>(q.coeff r).coeff y) dc
  rw[uhv,coeff_zero,coeff_zero,coeff_add,coeff_dXBi] at ee
  by_cases hr:r=0
  ·rw[if_pos hr,coeff_zero,add_zero] at ee;rw[cf,ee];exact dvd_zero _
  rw[if_neg hr,coeff_derivative] at ee
  have t:=eq_neg_of_add_eq_zero_left ee
  rw[cf,t]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (ih (r-1) (by omega) (y+1)) _)
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" =>Polynomial K
local notation "B" =>Polynomial (Polynomial K)
local notation "P" =>ContactPoly (Polynomial K)
local notation (priority:=high) "X" =>Polynomial.X
open ubw uf8
structure Gate (f:P) (h:B) (H:ℕ):Prop where
 hn:h≠0
 ht:peak h H
 all:∀ y,h∣cf f 1 y
 top:h=1\/head f≠0
def whL (a:B) (z:K):=a.map (evalRingHom z)
structure Clear {I:Type*} (x:I->K) (f:P) (h:B) (z:K):Prop where
 hn:whL h z≠0
 degree:(whL h z).natDegree=h.natDegree
 lead:IsCoprime (whL h z) (whL (head f) z)
 grid:∀ i,IsCoprime (whL h z) (X-C (x i))
def zKP (z:K) (p:A):P→+*A:=
 (evalRingHom p.derivative).comp ((mapRingHom (evalRingHom p)).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))))
theorem uApM (z:K) (p:A) (a:B):zKP z p (C (C a))=whL a z:=by
 simp[zKP,whL]
def qW6 (w W s q T:ℕ):(Slots w W s q T->K)→ₗ[K]P where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[uACE,Algebra.smul_def];rfl
def zJr (f:P) (n:ℕ):P→ₗ[K]P:=by
 classical
 exact if hf:Five f then FPT f hf n else 0
def zoW (f:P) (h:B) (w W s q T H b M N J:ℕ):
 (Slots w W s q T->K)→ₗ[K]Batch h s b M N H:=
 (batch h s b M N H).comp ((zJr f (J-4)).comp (qW6 w W s q T))
theorem zR7 {f g:P} {h:B} {b n:ℕ} (z:K) (p:A)
 (dv:∀r y,h^(2*b)∣cf (reduce f n g) r y)
 (hl:IsCoprime (whL h z) (whL (head f) z)) (root:evalContact (ubu f z) p=0):
 whL h z^(2*b)∣evalContact (ubu g z) p:=by
 let l:=zKP z p
 have e:l f=0:=root
 have d:C (C (h^(2*b)))∣reduce f n g:=by
  rw[C_dvd_iff_dvd_coeff];intro r;rw[C_dvd_iff_dvd_coeff];exact dv r
 obtain ⟨u,hu⟩:=zVz f g n
 have t:=congrArg l hu
 rw[map_add,map_mul,map_pow,map_mul,e,zero_mul] at t
 have du:=map_dvd l d
 rw[show l (C (C (h^(2*b))))=whL _ _ from uApM ..,whL,Polynomial.map_pow] at du
 rw[show l (C (C (head f)))=whL _ _ from uApM ..] at t
 apply (hl.pow (m:=2*b) (n:=n)).dvd_of_dvd_mul_left
 exact (dvd_add_right du).mp (t.symm ▸ dvd_zero _)
theorem uD2H {I:Type*} [Fintype I] (x:I↪K) (p:A) (n:I->ℕ)
 (root: ∀ i,(X-C (x i))^(n i)∣p) {f:P} {h:B} {z:K} {b:ℕ}
 (safe:Clear x f h z) (div:whL h z^(2*b)∣p)
 (load:p.natDegree<2*b*h.natDegree+∑ i,n i):p=0:=by
 obtain ⟨g,rfl⟩:=div
 by_cases e:g=0
 ·rw[e,mul_zero]
 rw[natDegree_mul (pow_ne_zero _ safe.hn) e,natDegree_pow,safe.degree] at load
 have hg:g=0:=ueP.uAYC x _ n
  (fun i=>((safe.grid i).symm.pow).dvd_of_dvd_mul_left (root i)) (by omega)
 exact (e hg).elim
open udH
structure Paid (f g:P) (h:B) (b:ℕ):Prop where
 lift:∀ z:K,IsCoprime (whL h z) (whL (head f) z)->∀ p:A,evalContact (ubu f z) p=0->
  whL h z^(2*b)∣evalContact (ubu g z) p
theorem paid {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w) (hj:5<=J)
 (hs:f.natDegree=1) (hi:contactDeriv f=0) (cap:∀i,(f.coeff i).natDegree<=5)
 (hc:(f.coeff 1).natDegree=4) (ht:mixed q f<=H)
 (hwf:wdeg w f<=D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Slots w W s q T->K) (ut:totalDegree (source q T u)<=J)
 (eu:zoW f h w W s q T H b M N J u=0):
 Paid f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 ·simp[e,whL]
 have hf:Five f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (upw.mp ut) r y (by omega)
 have hit:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold zoW zJr at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=unI hw u
 exact zR7 z p (qjI hf (qbY hwf ht) (qbY fw fm) gate.ht gate.all sl hg inv lm ln hit) hl hr
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
