import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP ujA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):planeMap x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem NativeAlphaData.TerminalData.resultant_order {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
 {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
 (data:A.TerminalData B r)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (x:L):
 ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+
  ord x (ext (planeMap (D.gj 2)))+ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))+
  4*ord x (ext data.S):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 let gamma:=ext (planeMap (C A.gamma))
 let a:=ext (planeMap (D.gj 2))
 let M:=ext (planeMap Ndom)
 let source:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let S:=ext data.S
 have gamman:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz Ndom (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega))
 have yn:source≠0:=en _ (nz _ (uic B.coprime).ne_zero)
 have sn:=en _ data.S_ne
 have ga:ord x gamma=0:=uiZ x _
 have res:ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
 have v:=congrArg (ord x) res
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn)
  (pow_ne_zero 4 sn),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an,
  ord_mul x (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn),ord_pow x gamman,ord_pow x mn,
  ord_pow x sn,ga] at v
 simpa only [Nat.cast_ofNat,mul_zero,zero_add] using v
theorem uAPz {D:ubN} (i:I) (x:L)
 (ix:x=jK (BinaryIRSProfile.domain i)):
 ((ubN.u05 (D.k i):ℕ):ℤ)<=ord x (ext (planeMap D.ResY)):=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS i)
theorem uDiB {D:ubN} (i:I) (three:D.k i=3)
 (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
 ord x (ext (planeMap (D.gj 2)))=1:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (u2c i three primitive).2.2.2
theorem uDiD {D:ubN} (i:I) (three:D.k i=3)
 (bn:D.gj 1≠0) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
 2<=ord x (ext (planeMap (D.gj 1)))-1:=by
 have h:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 rw[three] at h
 have e:3<=ord x (ext (planeMap (D.gj 1))):=by
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 linarith only[e]
theorem uBO9 {D:ubN} (i:I) (two:D.k i=2) (x:L)
 (ix:x=jK (BinaryIRSProfile.domain i)):
 if terminalExceptional D i then 1<=ord x (ext (planeMap (D.gj 2)))
 else ord x (ext (planeMap (D.gj 2)))=0:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 unfold terminalExceptional
 rw[two]
 by_cases h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 ·rw[if_pos ⟨rfl,h⟩]
  exact_mod_cast (rootMultiplicity_pos D.ucc).mpr h
 ·rw[if_neg (fun e=> h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace uAY1
private theorem ufc0:affineMoments 1048575 1938 14140 1939=![1880830,2430032360,0,2548069966870820,0x336829db0effcc2f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1938 14140 14141=![25534407,192592967702,0,0x2cd76c50bb6cb62,0x67c940764da73d935a,0,0,0]:=by
 apply udB 1048575 1938 14140 1939 6101 0 1938 0 1939 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1938 14140 16079=![27412329,220360862001,1214077219,0x334e84515b0536c,0x7f25d178292104d390,0x10aefe5b4871137de,18343796925881,1176745049221]:=by
 apply udB 1048575 1938 14140 14141 969 1 1937 2 1937 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1937 14136 1938=![1878891,2426274578,0,2544129652489061,0x334d08a7995cdc41,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1937 14136 14136=![25512516,192357904940,0,0x2cc9698bd117a18,0x679f64f328d112b82c,0,0,0]:=by
 apply udB 1048575 1937 14136 1938 6099 0 1937 0 1938 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1937 14136 14137=![25514453,192385286372,0,0x2ccb0b5a6d30f18,0x67a506dfb48a6e502c,0,0,0]:=by
 rw[show (14137:ℕ)=14136+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 1937 14136 16073=![27390437,220116393556,1212197360,0x333ff2078873648,0x7ef7eabc6de9125a80,0x10a71c24dcad027d4,18309936901696,1174315020736]:=by
 apply udB 1048575 1937 14136 14137 968 1 1937 2 1935 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1937 14136 16074=![27390438,220116409629,1212199297,0x333ff246516efee,0x7ef7ebb2cd74e151d6,0x10a71dffeb64bd8da,18309968035097,1174318772705]:=by
 rw[show (16074:ℕ)=16073+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 4819 1938=37185425390/\localMoment 4819 1938=145221857045565:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4819 1937=37169660079/\localMoment 4819 1937=145146029459047:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4818 1937=37152863407/\localMoment 4818 1937=145056058056844:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5248 1938=44752096073/\localMoment 5248 1938=187388045742340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5246 1937=44695928773/\localMoment 5246 1937=187077096699228:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5642 1938=52330021198/\localMoment 5642 1938=232697031069412:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5640 1937=52267272916/\localMoment 5640 1937=232329461917460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6048 1938=60768370873/\localMoment 6048 1938=286495708734340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6045 1937=60676965076/\localMoment 6045 1937=285921984513425:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1546,8332124707,180,94,428071,15886201597,(if q=1 then 24216229152 else 40490450778),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4819 21892 23434254915 404852795 q (373851504*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨4819,1938,823,1229,429,14140,373770108,23434254915,404852795,5939999900000000000,88128436620,2030886,17940553631⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999974007464*t+2452608551807*n₀+1226163681917*n₁-1105989739138*n₃-68562894499*tau+39892190733*E<=297979307333169747
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 uAY1.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot1.plan.Pass q t n₀ n₁ n₃ E tau\/
 Direct76.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot2.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:298266541879<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:uAY1.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:uAY1.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [uAY1.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hn1,hv]
 have f0:=uAY1.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold uAY1.rawFail at f0
 by_cases good:hot1.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inl good))
 have w1:hot1.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot1.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hv,hn1]
 have f1:=hot1.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold hot1.rawFail at f1
 by_cases good:Direct76.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inr (Or.inl good)))
 have w2:Direct76.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Direct76.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hv,hn1]
 have f2:=Direct76.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w2 good
 unfold Direct76.rawFail at f2
 by_cases good:hot2.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inr (Or.inr good)))
 have w3:hot2.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot2.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f3:=hot2.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w3 good
 unfold hot2.rawFail at f3
 exfalso
 linarith only[row,f0,f1,f2,f3,ht,hn0]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass|pass|pass
 ·exact uAY1.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot1.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact Direct76.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot2.pay hq f window kcap hi n3 d red S P Az native gap pass
end uAY1
end ProximityPrize.SubmissionBinaryLower
