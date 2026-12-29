import ProximityPrize.SubmissionBinaryLower.P6NewSharp77
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
namespace P6Gates77
/-!
The public entry points are p6Gates77 and scalarGates77. The first takes
only the native family and its nonpayment proof. The second transports
the result along the count equality used by the scalar collector.

A violation supplies positive interpolation margins. Total-degree plans
use four endpoints and graded plans use six vertices. All integer checks
are closed terms. The final assembly uses nonnegative row combinations.
-/
section
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
open BCHKSSubstitutionVanish udj
variable {K : Type} [Field K] [CharP K 2] {I R : Type*} [Fintype I] [Fintype R]
private theorem tightInterpolate {w W WF s q T H J:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T)
 (x:I->K) (y:I->K[X]) (hy: ∀ i,(y i).natDegree ≤ q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (regularDepth:R->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (total:totalDegree F=5)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd: ∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))) :
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s ≤ 2*l+j->j ≤ J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0):=by
 classical
 let U:=TotalSlots w W s q T J->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let out:=LinearMap.fst K U V
 let read:=(udH.extend w W s q T J).comp out
 let pair:=read.prod (LinearMap.snd K U V)
 let prim:=(primary primaryOrder orders x y fc).comp pair
 let regRows:(U×V) →ₗ[K] ((r:R)->
  ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)->K):=
  LinearMap.pi fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp read
 let rows:=prim.prod regRows
 have hw0:0 < w:=by omega
 have hfc:=heq ▸ height
 have unique : ∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨u,v⟩ eq eu
  have p:primary primaryOrder orders x y fc (udH.extend w W s q T J u,v)=0:=congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw [eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (udH.extend w W s q T J u,v) p uu
  simp [eu,vz]
 have sz :
  Module.finrank K (Rows K primaryOrder s q T ×
   ((r:R)->ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)->K)) +
  Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
   (J-totalDegree F)->K) < Module.finrank K (U×V):=by
  rw [slope,total]
  simp only [Rows,U,V,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul] using surplus
 obtain ⟨⟨u,v⟩,zero,notBad⟩:=uAAh rows out (totalMultiples F w W s q T J) unique sz
 let U':=udH.extend w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAWX F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 refine ⟨U',v,slope ▸ proper,u5o hw0 u,uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp,?_⟩
 have er:regRows (u,v)=0:=congrArg Prod.snd zero
 intro i l hl j lo hi
 have eo:ubo.uACT F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J
  (T+s*H) U'=0:=congrFun er i
 exact ubo.uAms F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
  (hy (reg i)) height U' eo l j hl lo hi
variable [DecidableEq I]
private theorem forcedLoad {J:Type*} [Fintype J] [DecidableEq J]
 (base extra boost A W:ℕ) (pos:0< base) (ap:0< A)
 (R T Az:Finset J) (m b:J->ℕ)
 (hm: ∀ i,m i=base+(if i∈R then extra else 0)+(if i∈T then boost else 0))
 (hb: ∀ i,b i=if i∈R then extra else 0)
 (Wcap:W<=2*(base*A+extra*R.card+boost*T.card)-1)
 (many:A<=Az.card) (forced:T⊆Az):
 W<∑ i,if i∈Az then 2*m i else 2*b i:=by
 have h (i:J):(if i∈Az then 2*m i else 2*b i)=
  ((if i∈Az then 2*base else 0)+(if i∈R then 2*extra else 0)+
   (if i∈T then 2*boost else 0)):=by
  by_cases fit:i∈Az
  ·simp only[ite_eq_left fit,hm]
   split_ifs<;>ring
  ·have absent:i∉T:=fun h => fit (forced h)
   simp only[ite_eq_right fit,ite_eq_right absent,hb,add_zero,zero_add]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 calc
  W<=2*(base*A+extra*R.card+boost*T.card)-1:=Wcap
  _<2*(base*A+extra*R.card+boost*T.card):=by
   apply Nat.sub_lt _ (by decide)
   positivity
  _<=2*(base*Az.card+extra*R.card+boost*T.card):=
   Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left base many) _) _)
  _=_:=by ring
private theorem tightResultant {w W WF s q T H J:ℕ} (hw:1< w) (hs:1<=s) (hH:H<=T)
 (x:I↪K) (y:I->K[X]) (hy: ∀ i,(y i).natDegree ≤ q)
 (k m b:I->ℕ) (reg:R->I) (br:R->ℕ)
 (marks: ∀ i,b i≠0->∃ r,reg r=i/\br r=b i)
 (R₀ T₀: Finset I) (base extra boost A:ℕ) (pos:0< base) (ap:0< A)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (hm: ∀ i,m i=base+(if i∈R₀ then extra else 0)+(if i∈T₀ then boost else 0))
 (hb: ∀ i,b i=if i∈R₀ then extra else 0)
 (Wcap:W<=2*(base*A+extra*R₀.card+boost*T₀.card)-1)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
 (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree ≤ 5)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree ≤ J+4*s/\
  E.card ≤ Fintype.card R*H/\(∀ j a,((Q.coeff j).coeff a).natDegree ≤ T+s*H)/\
  ucT.Weighted.ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s ≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree ≤ w->evalContact (ubu F z) P=0->
   (∀ i,i∈Az↔P.eval (x i)=(y i).eval z)->
   A<=Az.card->T₀⊆Az->
   triEval Q z P=0:=by
 obtain ⟨u,v,n,td,pr,re⟩:=tightInterpolate hw hs hH x y hy k m reg br fc F heq height
  hirr slope inv hirrK total ord exactOrd surplus
 have deg:=uq4 F (source q T u) s J (fdeg 0) quartic.le td
 obtain ⟨Q',E,qn,qd,ec,zd,wt,ordQ,cap⟩:=urR hw hs x y reg (Empty.elim:Empty->I)
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi => Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)
 refine ⟨Q',E,qn,qd,ec,zd,wt,ordQ,?_⟩
 intro z hz P Az pd root fit many forced
 have load:=forcedLoad base extra boost A W pos ap R₀ T₀ Az m b hm hb Wcap many forced
 exact cap z hz P Az pd root fit load
end
open scoped Classical BigOperators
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
open udH (linearDimension TotalSlots)
open Residual6477
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open P6NewSharp77 Guard77
attribute [local irreducible] rankKerD localMoment
set_option synthInstance.maxSize 4096
private structure Bill where
 p:Plan
 lo:CapWitness
 hi:ℕ
 r:Row
 d:Data
private def wit (b:Bill) (q:ℕ):CapWitness:=
 if q=1 then b.lo else {b.lo with Ch:=b.hi}
private abbrev Price (b:Bill) (q:ℕ):=
 uhe.allowance b.p.b (b.p.J+4*b.p.s) b.p.W b.p.D q ((b.p.T+b.p.s*42)*q)
  (5936200000000000000*q) (wit b q)=true
private abbrev Both (b:Bill):=Price b 1/\Price b 2
private theorem priced {b:Bill} {q:ℕ} (h:Both b) (hq:q=1\/q=2):Price b q:=by
 rcases hq with rfl|rfl
 ·exact h.1
 ·exact h.2
private def pt (x:Counts):Point:=⟨x.t,x.n,x.m,x.v,x.z,x.e,0⟩
private abbrev Four (p:Plan):=p.x=0/\p.L=0/\p.U=0
private def shortVec (s J:ℕ):Fin 8->ℕ:=
 let v:=udH.moments 1048575 s (J+1)
 ![v.1,v.2.1,0,v.2.2.1,v.2.2.2,0,0,0]
private def shortData (p:Plan):Data:=
 {inputs p with src:=shortVec p.s p.J,cof:=shortVec (p.s-1) (p.J-5)}
private abbrev ShortRoom (p:Plan) (x:Counts):=
 1048575*(p.J:ℤ)<=p.affineWeight x.n x.m x.v x.e/\
 1048575*((p.J-5:ℕ):ℤ)<=p.affineWeight x.n x.m x.v x.e-(x.t+5242874)
private def shortMargin (p:Plan) (q H:ℕ) (x:Counts):ℤ:=
 let W:=p.affineWeight x.n x.m x.v x.e
 Plan.part (shortVec p.s p.J) q 0 (W+1) 0 (p.T*q) -
 Plan.part (shortVec (p.s-1) (p.J-5)) q 0 (W-(x.t+5242874)+2) 0 (p.T*q-H) -
 2*p.groupedDebt q H x.n x.m x.v (2097152-x.n-x.m-x.v-x.e) x.e
private theorem shortEq (p:Plan) (q H:ℕ) (x:Counts) :
 (corner p (shortData p) q H 0).eval (pt x)=shortMargin p q H x:=by
 have z (s J:ℕ) (T:ℤ):seedSlope (shortVec s J) q 0 T=0:=by
  change -((T+1)*(0:ℕ)-q*(0:ℕ)-(0:ℤ)*(0:ℕ))=0
  simp
 have localEq (m k:ℕ) :
  cost (sample p.s m k) q ((p.T:ℤ)*q) H=p.localCost q (p.T*q) H m k:=by
  simp only [cost,sample,Plan.localCost,Nat.cast_mul]
 have part (M:Fin 8->ℕ) (W T:ℤ) :
  Plan.part M q 0 W 0 T=W*Guard77.slope M q 0 T+intercept M q 0 T:=by
  simp only [Plan.part,Guard77.slope,intercept]
  ring
 simp only [shortData,inputs,capture,corner,Nat.cast_zero,z,localEq,Row.eval,
  shortMargin,pt,part,Plan.groupedDebt,Plan.affineWeight,Nat.cast_mul]
 ring
private def Interpolates (H U:ℕ) (a b c:ℤ):=(U:ℤ)*a=((U:ℤ)-H)*b+H*c
private theorem interpolateMargin (p:Plan) (x:Counts) (q H U:ℕ) :
 Interpolates H U (shortMargin p q H x) (shortMargin p q 0 x) (shortMargin p q U x):=by
 have const (a:ℤ):Interpolates H U a a a:=by unfold Interpolates;ring
 have arg:Interpolates H U H 0 U:=by unfold Interpolates;ring
 have add {a b c d e f:ℤ} (h:Interpolates H U a b c) (k:Interpolates H U d e f) :
  Interpolates H U (a+d) (b+e) (c+f):=by
  unfold Interpolates at h k ⊢
  rw [mul_add,h,k,mul_add,mul_add]
  omega
 have sub {a b c d e f:ℤ} (h:Interpolates H U a b c) (k:Interpolates H U d e f) :
  Interpolates H U (a-d) (b-e) (c-f):=by
  unfold Interpolates at h k ⊢
  rw [mul_sub,h,k,mul_sub,mul_sub]
  omega
 have left {a b c d:ℤ} (h:Interpolates H U a b c) :
  Interpolates H U (d*a) (d*b) (d*c):=by
  unfold Interpolates at h ⊢
  rw [mul_left_comm,h,mul_add,mul_left_comm d,mul_left_comm d (H:ℤ)]
 have right {a b c d:ℤ} (h:Interpolates H U a b c) :
  Interpolates H U (a*d) (b*d) (c*d):=by
  rw [mul_comm a,mul_comm b,mul_comm c]
  exact left h
 simp only [shortMargin,Plan.part,Plan.groupedDebt,Plan.localCost,Nat.cast_zero]
 repeat' first | exact const _ | exact arg | apply sub | apply add | apply left | apply right
private theorem shortPos {p:Plan} {x:Counts} {q:ℕ} (hq:q=1\/q=2)
 (s:0 < shortMargin p q 0 x) (t:0 < shortMargin p q (42*q) x)
 (H:ℕ) (hi:H<=42*q):0 < shortMargin p q H x:=by
 have id:=interpolateMargin p x q H (42*q)
 unfold Interpolates at id
 push_cast at id
 have u:=mul_le_mul_of_nonneg_left (show 1<=shortMargin p q 0 x by omega)
  (show 0<=42*(q:ℤ)-H by omega)
 have v:=mul_le_mul_of_nonneg_left (show 1<=shortMargin p q (42*q) x by omega)
  (Int.natCast_nonneg H)
 rw [mul_one] at u v
 apply pos_of_mul_pos_right _ (show (0:ℤ)<=42*q by positivity)
 omega
private theorem seed {p:Plan} {q H:ℕ} (h:p.Valid) (hi:H<=42*q) :
 H<=p.T*q/\q*p.J<=p.T*q+1/\q*(p.J-5)<=p.T*q-H+1/\
 q*(p.s+2*(p.b+p.r+p.u+p.x))<=p.T*q-H+1:=by
 have u:=Nat.mul_le_mul_right q h.seed
 have v:=Nat.mul_le_mul_left q (Nat.sub_le p.J 5)
 ring_nf at u v ⊢
 all_goals omega
open Residual6477.Plan (excTwo)
private theorem regDepth (p:Plan) {u₀ u₁ : I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i ∈ regular f) :
 p.primaryDepth f i=p.b+p.r/\p.missDepth f i=p.r:=by
 obtain ⟨k,e⟩:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=by simp [three,k]
 have ne:i ∉ excTwo f:=by simp [excTwo,e]
 simp [Plan.primaryDepth,Plan.missDepth,h,nt,ne]
private theorem splitCost (p:Plan) {u₀ u₁ : I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap : ∀ i,f.k i ≤ 3) (T H:ℕ) :
 (∑ i,p.localCost q T H (p.primaryDepth f i) (f.k i))=
 (count f.k 0:ℤ)*p.localCost q T H p.b 0+(count f.k 1:ℤ)*p.localCost q T H p.b 1 +
 (exceptionalCount f:ℤ)*p.localCost q T H (p.b+p.x) 2 +
 ((regular f).card:ℤ)*p.localCost q T H (p.b+p.r) 2 +
 (count f.k 3:ℤ)*p.localCost q T H (p.b+p.u) 3:=by
 let level (k:ℕ):=Finset.univ.filter (fun i => f.k i=k)
 have each (i:I):p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (if i ∈ level 0 then p.localCost q T H p.b 0 else 0) +
  (if i ∈ level 1 then p.localCost q T H p.b 1 else 0) +
  (if i ∈ excTwo f then p.localCost q T H (p.b+p.x) 2 else 0) +
  (if i ∈ regular f then p.localCost q T H (p.b+p.r) 2 else 0) +
  (if i ∈ three f then p.localCost q T H (p.b+p.u) 3 else 0):=by
  have:=kcap i
  interval_cases hk:f.k i <;> simp [Plan.primaryDepth,level,excTwo,regular,three,hk]
  by_cases e:exceptional f i <;> simp [e]
 simp only [each,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
  Finset.sum_const,nsmul_eq_mul]
 rw [show (excTwo f).card=exceptionalCount f from uu8.ud4 f]
 rfl
private def debt (p:Plan) (b:Inputs) (H:ℕ):=
 p.groupedDebt b.q H b.counts.n b.counts.m b.counts.v
  (2097152-b.counts.n-b.counts.m-b.counts.v-b.counts.e) b.counts.e
private def primary (p:Plan) (b:Inputs):=
 ∑ i,Fintype.card (Seeds (p.primaryDepth b.f i) p.s b.q (p.T*b.q))
private def secondary (p:Plan) (b:Inputs) (H:ℕ):=
 ∑ i,Fintype.card (Seeds (p.primaryDepth b.f i-b.f.k i) (p.s-1) b.q (p.T*b.q-H))
private theorem debtEq {p:Plan} {H:ℕ} (ok:p.Valid) (b:Inputs)
 (hi:H<=42*b.q) :
 debt p b H=(primary p b:ℤ)-secondary p b H +
 ((regular b.f).card:ℤ)*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*
  (((p.T*b.q:ℕ):ℤ)+p.s*H+1)-p.refund*b.q) +
 (exceptionalCount b.f:ℤ)*(p.L*(((p.T*b.q:ℕ):ℤ)+1)+p.U*H):=by
 let T:=p.T*b.q
 obtain ⟨ht,_,_,bound⟩:=seed ok hi
 have each (i:I):p.localCost b.q T H (p.primaryDepth b.f i) (b.f.k i)=
  (Fintype.card (Seeds (p.primaryDepth b.f i) p.s b.q T):ℤ) -
  Fintype.card (Seeds (p.primaryDepth b.f i-b.f.k i) (p.s-1) b.q (T-H)):=by
  have hd:p.primaryDepth b.f i<=p.b+p.r+p.u+p.x:=by
   unfold Plan.primaryDepth;split_ifs <;> omega
  have a:=udb (p.primaryDepth b.f i) p.s b.q T
   ((Nat.mul_le_mul_left b.q (show p.s+2*p.primaryDepth b.f i<=p.s+2*(p.b+p.r+p.u+p.x) by omega)).trans
    (bound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1)))
  have c:=udb (p.primaryDepth b.f i-b.f.k i) (p.s-1) b.q (T-H)
   ((Nat.mul_le_mul_left b.q (by omega:p.s-1+2*(p.primaryDepth b.f i-b.f.k i)<=
    p.s+2*(p.b+p.r+p.u+p.x))).trans bound)
  change H<=T at ht
  zify [ht] at a c
  unfold Plan.localCost
  omega
 have eq:=splitCost p b.f b.kcap T H
 simp only [each,Finset.sum_sub_distrib,<- Nat.cast_sum] at eq
 have nr:=uu8.nr_eq_aux (uu8.ugn b.f b.kcap).1
 dsimp only [debt,Plan.groupedDebt,Inputs.counts,primary,secondary]
 rw [<- nr]
 dsimp only [T] at eq
 rw [eq]
private theorem weightFacts {p:Plan} (ok:p.Valid) (b:Inputs)
 (hi:b.f.WF<=5669630):b.f.WF<=p.weight b.f/\
 (p.weight b.f:ℤ)=p.affineWeight b.counts.n b.counts.m b.counts.v b.counts.e:=by
 obtain ⟨partition,h3⟩:=uu8.ugn b.f b.kcap
 have nr:=uu8.nr_eq_aux partition
 dsimp only [Plan.weight,Plan.affineWeight,Inputs.counts]
 rw [show A=1476740 from rfl,h3,show (excTwo b.f).card=exceptionalCount b.f from uu8.ud4 b.f]
 have:=ok.base
 have pos:1<=2*(p.b*1476740+p.r*(regular b.f).card+p.u*count b.f.k 3+p.x*exceptionalCount b.f):=by omega
 constructor
 ·omega
 ·push_cast [Nat.cast_sub pos]
  rw [nr]
private theorem linearEq (W s q T J c:ℕ) (hs:0 < s) (room:1048575*J<=W)
 (bound:q*J<=T+1) :
 (linearDimension 1048575 W s q T J c:ℤ)=
 Plan.part (shortVec s J) q 0 ((W:ℤ)+c) 0 T:=by
 have a:=udH.ulF 1048575 W s q T J c hs (by decide) room bound
 let M:=udH.moments 1048575 s (J+1)
 change (linearDimension _ _ _ _ _ _ _:ℤ)=
  ((W:ℤ)+c)*(((T:ℤ)+1)*M.1-q*M.2.1-0*(0:ℕ))-((T:ℤ)+1)*M.2.2.1+
   q*M.2.2.2+0*(0:ℕ)-0*(((T:ℤ)+1)*(0:ℕ)-q*(0:ℕ)-0*(0:ℕ))
 dsimp only [M]
 dsimp only at a
 zify at a
 ring_nf at a ⊢
 omega
private theorem shortSurplus {p:Plan} (ok:p.Valid) (z:Four p)
 (b:Inputs) (hi:b.f.WF<=5669630) (space:ShortRoom p b.counts)
 (pass : ∀ H,H ≤ 42*b.q->0 < shortMargin p b.q H b.counts) :
 let T:=p.T*b.q
 let H:=mixed b.q b.f.F
 let W:=p.weight b.f
 primary p b+(regular b.f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J b.q (T+p.s*H)) +
 Fintype.card (TotalSlots wY (W-b.f.WF) (p.s-1) b.q (T-H) (p.J-5)) <
 Fintype.card (TotalSlots wY W p.s b.q T p.J)+secondary p b H:=by
 intro T H W
 have height:H<=42*b.q:=b.window.height
 obtain ⟨ht,sr,cr,_⟩:=seed ok height
 obtain ⟨wf,weight⟩:=weightFacts ok b hi
 have t:b.counts.t+5242874=(b.f.WF:ℤ):=sub_add_cancel _ _
 unfold ShortRoom at space
 rw [<- weight,t] at space
 have a:1048575*p.J<=W:=by exact_mod_cast space.1
 have c:1048575*(p.J-5)<=W-b.f.WF:=by
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub (show b.f.WF<=W from wf)]
  exact space.2
 have low:=(udH.uki 1048575 W p.s b.q T p.J (by decide) a).1
 have high:=(udH.uki 1048575 (W-b.f.WF) (p.s-1) b.q (T-H) (p.J-5) (by decide) c).2
 have hs:=ok.depth
 zify at low high
 rw [linearEq _ _ _ _ _ _ (by omega) a sr] at low
 rw [linearEq _ _ _ _ _ _ (by omega) c cr,Nat.cast_sub (show b.f.WF<=W from wf),
  Nat.cast_sub (show H<=T from ht)] at high
 have pos:=pass H height
 unfold shortMargin at pos
 rw [<- weight,t] at pos
 change 0 < Plan.part (shortVec p.s p.J) b.q 0 ((W:ℤ)+1) 0 (p.T*b.q) -
  Plan.part (shortVec (p.s-1) (p.J-5)) b.q 0 ((W:ℤ)-b.f.WF+2) 0 (p.T*b.q-H) -
  2*debt p b H at pos
 have de:=debtEq ok b height
 have bound:=Nat.mul_le_mul_right b.q ok.seed
 have card:=p.regularCost ok b.q T H (by dsimp only [T];ring_nf at bound ⊢;omega)
 apply Int.ofNat_lt.mp
 rw [z.2.1,z.2.2] at de
 rw [show wY=1048575 from rfl]
 push_cast
 rw [card]
 dsimp only [T] at low high ⊢
 push_cast at de low high ⊢
 simp only [zero_mul,mul_zero,add_zero] at de
 omega
private def Found (p:Plan) (b:Inputs):Prop:=
 let H:=mixed b.q b.f.F
 ∃ (Q:BiPoly (Polynomial K)) (excluded:Finset K),Q ≠ 0/\Q.natDegree ≤ p.J+4*p.s/\
  excluded.card<=Fintype.card (Fin (regular b.f).card)*H/\
  (∀ j a,((Q.coeff j).coeff a).natDegree ≤ p.T*b.q+p.s*H)/\
  ubm Q wY+2*p.r*(regular b.f).card<=p.weight b.f+p.s*(b.f.WF-(wY-1))/\
  (∀ i,resultantOrder (p.primaryDepth b.f i) (b.f.k i) p.s ≤
   lineOrd Q (BinaryIRSProfile.domain i) (linePow b.u₀ b.u₁ b.q i) +
   (if i ∈ regular b.f then 2*p.r else 0))/\
  ∀ z ∉ excluded,∀ (P:K[X]) (Az:Finset I),P.natDegree ≤ wY->
   evalContact (ubu b.f.F z) P=0->
   (∀ i,i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow b.u₀ b.u₁ b.q i).eval z)->
   A<=Az.card->three b.f ⊆ Az->BCHKSSubstitutionVanish.triEval Q z P=0
private theorem shortTests {n m:ℕ} (a:Fin n->ℕ) (s r J q T:ℕ)
 (h : ∀ i,a i=m) :
 (∑ i,Fintype.card (ubo.TightTests (a i) s r J q T))=n*Fintype.card (ubo.TightTests m s r J q T):=by
 simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
private theorem shortFind {p:Plan} (ok:p.Valid) (z:Four p)
 (b:Inputs) (hi:b.f.WF<=5669630) (space:ShortRoom p b.counts)
 (pass : ∀ H,H ≤ 42*b.q->0 < shortMargin p b.q H b.counts):Found p b:=by
 let f:=b.f
 let H:=mixed b.q f.F
 let T:=p.T*b.q
 obtain ⟨r,rm,ro⟩:=uu8.uex (regular f)
 have radius (i:I):p.missDepth f i=if i ∈ regular f then p.r else 0:=by
  simp [Plan.missDepth,z.1]
 have marks (i:I) (h:p.missDepth f i≠0) : ∃ j,r j=i/\p.r=p.missDepth f i:=by
  by_cases hr:i ∈ regular f
  ·exact (ro i hr).imp (fun _ a => ⟨a,(regDepth p f i hr).2.symm⟩)
  simp [radius,hr] at h
 have hs:=ok.depth
 have hb:=ok.base
 refine tightResultant (W:=p.weight f) (s:=p.s) (T:=T) (H:=H) (q:=b.q) (J:=p.J)
  (by decide:1<wY) (by omega) (seed ok b.window.height).1
  BinaryIRSProfile.domain (linePow b.u₀ b.u₁ b.q) (ubx.ugF _ _ _) f.k (p.primaryDepth f)
  (p.missDepth f) r (fun _ => p.r) marks (regular f) (three f) p.b p.r p.u A
  (by omega) (by decide) (fun i h => (ro i h).imp (fun _ a => ⟨a,rfl⟩))
  (fun i => by simp [Plan.primaryDepth,z.1]) radius (by simp [Plan.weight,z.1])
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
  (udH.urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
  (fun j => (Finset.mem_filter.mp (rm j)).2.1) (fun j => (Finset.mem_filter.mp (rm j)).2.2) ?_
 have same (j):=(regDepth p f _ (rm j)).1
 rw [shortTests (fun j => p.primaryDepth f (r j)) p.s p.r p.J b.q (T+p.s*H) same,f.fw]
 exact shortSurplus ok z b hi space pass
private theorem site {k r v x l:ℕ} (p:Plan) (hk:k<=3)
 (h:resultantOrder (p.b+r+v+x) k p.s<=l+2*r) :
 2*(p.b:ℤ)+2*v+p.s*(2*(k:ℤ)-1)<=l:=by
 interval_cases k <;> simp [resultantOrder] at h ⊢ <;> omega
private theorem orders {ι : Type} [DecidableEq ι] (p:Plan) (k l : ι->ℕ)
 (R V E Az:Finset ι) (cap : ∀ i,k i ≤ 3) (forced:V ⊆ Az)
 (ord : ∀ i,resultantOrder (p.b+(if i∈R then p.r else 0)+(if i∈V then p.u else 0)+
  (if i∈E then p.x else 0)) (k i) p.s<=l i+(if i∈R then 2*p.r else 0)) :
 (Az.card:ℤ)*(2*p.b)+(V.card:ℤ)*(2*p.u)+p.s*(∑ i∈Az,(2*(k i:ℤ)-1))<=
  ∑ i∈Az,(l i:ℤ):=by
 have o (i : ι):2*(p.b:ℤ)+(if i∈V then 2*(p.u:ℤ) else 0)+p.s*(2*(k i:ℤ)-1)<=l i:=by
  have t:=site (r:=if i∈R then p.r else 0) (v:=if i∈V then p.u else 0)
   (x:=if i∈E then p.x else 0) (l:=l i) p (cap i)
   (by simpa only [mul_ite,mul_zero] using ord i)
  simpa only [Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero] using t
 have s:=Finset.sum_le_sum (s:=Az) (fun i _ => o i)
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_mem,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at s
 simpa only [nsmul_eq_mul] using s
private theorem account {p:Plan} {wf n v e w:ℕ} (ok:p.Valid)
 (hi:wf<=5669630) (lo:1048574<=wf) (ev:e+3*v<=285962)
 (wt:w+2*p.r*n<=2*(p.b*1476740+p.r*n+p.u*v+p.x*e)-1+p.s*(wf-1048574)) :
 w ≤ p.W/\∀ (m:ℕ) (cost a:ℤ),
  (m:ℤ)*(2*p.b)+(v:ℤ)*(2*p.u)+p.s*a<=cost->
  (wf:ℤ)-1048574-a<=82300->
  (w:ℤ)-cost+2*p.b*((m:ℤ)-1476740)<=p.D:=by
 have hb:=ok.base
 have W:=ok.weightCap v e ev
 have D:=ok.deficit
 have pos:1<=2*(p.b*1476740+p.r*n+p.u*v+p.x*e):=by omega
 have xe:=Nat.mul_le_mul_left p.x (show e<=285962 by omega)
 have sw:=Nat.mul_le_mul_left p.s (show wf-1048574<=5669630-1048574 by omega)
 zify [pos,lo] at wt xe sw W D
 constructor
 ·apply Int.ofNat_le.mp
  ring_nf at wt sw W
  omega
 ·intro m cost a charge gap
  have delta:=mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg p.s)
  ring_nf at wt xe D charge delta ⊢
  omega
private theorem settle (b:Inputs) (hi:b.f.WF<=5669630)
 (ev:exceptionalCount b.f+3*(three b.f).card<=285962)
 (bill:Bill) (ok:bill.p.Valid)
 (pr:Price bill b.q) (found:Found bill.p b):b.Paid:=by
 let p:=bill.p
 let H:=mixed b.q b.f.F
 have height:H<=42*b.q:=b.window.height
 obtain ⟨Q,excluded,nz,deg,exc,sc,wt,ord,roots⟩:=found
 have ev' : (excTwo b.f).card+3*(three b.f).card<=285962:=by
  rw [show (excTwo b.f).card=exceptionalCount b.f from uu8.ud4 b.f]
  exact ev
 have hw:wY-1=1048574:=by decide
 have lo:=b.f.lower
 unfold Plan.weight at wt
 rw [hw,show A=1476740 from rfl] at wt
 rw [hw] at lo
 obtain ⟨qw,bound⟩:=account ok hi lo ev' wt
 have upper (j a:ℕ):((Q.coeff j).coeff a).natDegree<=(p.T+p.s*42)*b.q:=by
  exact (sc j a).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left p.s height) (p.T*b.q)).trans_eq
   (by ring))
 have root (z:K) (hz:z ∈ b.S \ excluded):BCHKSSubstitutionVanish.triEval Q z (b.P z)=0:=by
  obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp hz
  obtain ⟨d⟩:=b.native z mem
  apply roots z out (b.P z) (b.Az z) (d.message ▸ d.D.hPdeg) _ _ (d.fitSet ▸ d.D.hAz_card) (uld.upI d)
  ·rw [<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  ·intro i
   rw [ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
 have deficit (z:K) (hz:z ∈ b.S \ excluded) :
  (ubm Q wY:ℤ)-(∑ i∈b.Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow b.u₀ b.u₁ b.q i):ℤ))+
  2*(p.b:ℤ)*((b.Az z).card-(A:ℤ))<=p.D:=by
  have mem:=(Finset.mem_sdiff.mp hz).1
  obtain ⟨d⟩:=b.native z mem
  have a:G_val b.f.WF b.f.k (b.Az z)<=(82300:ℤ):=by have:=b.gap z mem;omega
  rw [uld.uz9 d b.kcap] at a
  exact bound _ _ _ (orders p b.f.k (fun i => lineOrd Q (BinaryIRSProfile.domain i)
   (linePow b.u₀ b.u₁ b.q i)) (regular b.f) (three b.f) (excTwo b.f) (b.Az z)
   b.kcap (uld.upI d) ord) a
 let cost:=5936200000000000000*b.q
 have invoice:SliceTicket b.u₀ b.u₁ b.q (b.S \ excluded) b.P b.Az cost:=
  .lineOrder Q p.b (p.J+4*p.s) ((p.T+p.s*42)*b.q) p.W p.D
   (wit bill b.q) pr nz deg upper qw root deficit
 have size:(regular b.f).card<=2097152:=by
  have:=(uu8.ugn b.f b.kcap).1
  omega
 rw [Fintype.card_fin] at exc
 refine ⟨excluded,1,fun _ => b.S \ excluded,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => invoice,?_⟩
 ·intro z hz
  by_cases h:z ∈ excluded
  ·exact Finset.mem_union_left _ h
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,h⟩⟩)
 ·rw [Fin.sum_univ_one,Nat.add_comm]
  exact Nat.add_le_add_left (exc.trans (Nat.mul_le_mul size height)) cost
private def blockSum (a k:ℕ) (e n e' n' de dn:ℤ) (i:Fin 8):ℤ:=
 cubicTotal (fun j => rowLine 1048575 a e n 2 de dn j i) k +
 cubicTotal (fun j => rowLine 1048575 ((a:ℤ)+1) e' n' 2 de dn j i) k
private theorem sumPairs (s J a k:ℕ) (e n e' n' de dn:ℤ) (i:Fin 8)
 (h : ∀ j < k,(cut J (a+2*j):ℤ)=e+de*j/\(diagonalWidth s J (a+2*j):ℤ)=n+dn*j)
 (h' : ∀ j < k,(cut J (a+2*j+1):ℤ)=e'+de*j/\(diagonalWidth s J (a+2*j+1):ℤ)=n'+dn*j) :
 48*(affineMoments 1048575 s J (a+2*k) i:ℤ)=
 48*(affineMoments 1048575 s J a i:ℤ)+blockSum a k e n e' n' de dn i:=by
 unfold blockSum
 rw [<- add_assoc]
 exact pairInterval _ _ _ _ _ _ _ _ _ _ _ _
  (fun j hj => uAqJ _ _ _ _ j _ _ _ _ _ i (by decide) (by omega) (h j hj).1 (h j hj).2)
  (fun j hj => uAqJ _ _ _ _ j _ _ _ _ _ i (by decide) (by omega) (h' j hj).1 (h' j hj).2)
private abbrev ShortCheck (s J:ℕ) (v:Fin 8->ℕ):=
 let k:=(J-s)/2
 let a:=s+1+2*k
 1<=s/\s<=J/\v 2=0/\v 5=0/\v 6=0/\v 7=0/\
 ∀ i,2*earlyNumerator 1048575 (s+1:ℕ) i +
  blockSum (s+1) k 0 s 0 ((s:ℤ)+1) 0 0 i +
  (if a=J+1 then 0 else 48*(ukP 1048575 s (J+1) a i:ℤ))=48*(v i:ℤ)
private theorem readShort {s J:ℕ} {v:Fin 8->ℕ} (h:ShortCheck s J v) :
 shortVec s J=v:=by
 let k:=(J-s)/2
 obtain ⟨hs,le,v2,v5,v6,v7,num⟩:=h
 have eq:affineMoments 1048575 s (J+1) (J+1)=v:=by
  funext i
  have base:=uB7w 1048575 s (J+1) (s+1) (by decide) le_rfl (by omega) i
  rw [show ((1048575:ℕ):ℤ)=1048575 by decide] at base
  have f:=sumPairs s (J+1) (s+1) k 0 s 0 ((s:ℤ)+1) 0 0 i
   (by intro j hj;dsimp only [k] at hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
   (by intro j hj;dsimp only [k] at hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega)
  have last:J<=s+1+2*k/\s+1+2*k<=J+1:=by dsimp only [k];omega
  have e:=num i
  by_cases hn:s+1+2*k=J+1
  ·rw [if_pos hn] at e
   rw [hn] at f
   dsimp only [k] at f
   omega
  ·rw [if_neg hn] at e
   have nf:=momentsNext 1048575 s (J+1) (s+1+2*k)
   have z:=congrFun nf i
   rw [Pi.add_apply,show s+1+2*k+1=J+1 by omega] at z
   dsimp only [k] at f z
   omega
 unfold shortVec
 rw [ueX.uj1,eq]
 funext i
 fin_cases i <;> simp [v2,v5,v6,v7]
private abbrev ShortDataCheck (p:Plan) (d:Data):=
 ShortCheck p.s p.J d.src/\ShortCheck (p.s-1) (p.J-5) d.cof/\
 SampleCheck p.s p.b 0 d.zero/\SampleCheck p.s p.b 1 d.one/\
 SampleCheck p.s (p.b+p.x) 2 d.exc/\SampleCheck p.s (p.b+p.r) 2 d.reg/\
 SampleCheck p.s (p.b+p.u) 3 d.three
private theorem readShortData {p:Plan} {d:Data} (h:ShortDataCheck p d):shortData p=d:=by
 obtain ⟨src,cof,i,j,k,l,m⟩:=h
 unfold shortData inputs capture
 dsimp only
 rw [readShort src,readShort cof,readSample _ _ _ _ i,readSample _ _ _ _ j,
  readSample _ _ _ _ k,readSample _ _ _ _ l,readSample _ _ _ _ m]
private abbrev CheckedPlan (p:Plan):=
 3000<=p.b/\2<=p.s/\5<=p.J/\2*(p.b+p.r)<=p.J+p.s/\
 ubo.usd (p.b+p.r) p.s p.r p.J=6*p.refund/\
 p.J+42*p.s+2*(p.b+p.r+p.u+p.x)+42<=p.T/\
 p.s*82300+2*p.x*285962<=p.D+1/\
 2*(p.b*1476740+(p.u-3*p.x)*95320+p.x*285962)+p.s*4621056<=p.W+1/\
 p.L=2*p.x*(p.s+p.x)/\
 6*(p.U:ℤ)=6*(p.J+p.s+1:ℤ)*p.x*(p.s+p.x)+
  7*(3*(p.s+1:ℤ)*p.x*((p.x:ℤ)-1)+2*p.x*((p.x:ℤ)-1)*(2*(p.x:ℤ)-1))/\
 p.cap=5936200000000000000
private theorem valid {p:Plan} (h:CheckedPlan p):p.Valid/\p.cap=5936200000000000000:=by
 obtain ⟨base,depth,degree,room,refund,seed,deficit,weight,l,u,c⟩:=h
 refine ⟨⟨base,depth,by omega,room,refund,seed,deficit,?_,l,u⟩,c⟩
 intro v e ev
 have he:=Nat.mul_le_mul_left p.x ev
 have hv:=Nat.mul_le_mul_left (p.u-3*p.x) (show v<=95320 by omega)
 have hu:=Nat.mul_le_mul_right v (show p.u<=p.u-3*p.x+3*p.x by omega)
 generalize p.u-3*p.x=r at weight hv hu
 ring_nf at he hv hu weight ⊢
 omega
private def flipRow (r:Row):Row:=⟨-r.t,-r.n,-r.m,-r.v,-r.z,-r.e,-r.N,-r.c⟩
private theorem flipBound {x:Point} {r:Row} (pos:0 < r.eval x):(flipRow r).eval x<=0:=by
 have eq:(flipRow r).eval x=-r.eval x:=by simp only [flipRow,Row.eval];ring
 rw [eq]
 omega
private theorem bound {x:Point} (nn:x.Nonneg) {r:Row} (k:ℕ)
 {s:Row} (h:s.eval x<=0) (check:0 < k/\s.Dominates (Row.scale k r)):r.eval x<=0:=by
 by_contra! pos
 exact (not_lt_of_ge h) (Row.promote nn pos (b:=1) check.1
  (by simpa only [Row.scale,Nat.cast_one,one_mul] using check.2))
private def shortNeed (p:Plan):Row:=
 ⟨1,2*p.r,2*p.r,2*((p.r:ℤ)-p.u),0,2*((p.r:ℤ)-p.x),0,
  1048575*(p.J:ℤ)+1-2*(p.b*1476740+p.r*2097152:ℤ)⟩
private theorem shortWidth {x:Counts} {p:Plan} (hj:5<=p.J) (ht:0<=x.t)
 (h:(shortNeed p).eval (pt x)<=0):ShortRoom p x:=by
 have eq:(shortNeed p).eval (pt x)=
  1048575*(p.J:ℤ)-p.affineWeight x.n x.m x.v x.e+x.t:=by
  dsimp only [shortNeed,Row.eval,pt,Plan.affineWeight]
  ring
 rw [eq] at h
 unfold ShortRoom
 push_cast [Nat.cast_sub hj]
 omega
private abbrev Space (p:Plan) (x:Counts):=p.Width x.t x.n x.m x.v x.e x.z
private theorem gradedWidth {x:Counts} {p:Plan} (hp:p.Valid) (ht:x.z<=x.t)
 (h:(need p).eval (pt x)<=0):Space p x:=by
 have hs:1<=p.s:=le_trans (by decide) hp.depth
 have hj:=hp.degree
 have he:(need p).eval (pt x)=
  1048575*((p.J:ℤ)+p.s)+p.s*x.z-p.affineWeight x.n x.m x.v x.e+x.t-x.z:=by
  dsimp only [need,Row.eval,pt,Plan.affineWeight]
  ring
 rw [he] at h
 unfold Space Plan.Width
 push_cast [Nat.cast_sub hs,Nat.cast_sub hj]
 simp only [sub_mul,one_mul]
 constructor <;> omega
private def short41b:Row:=⟨1000,2556,1278,-1210,0,0,0,-317345000⟩
private def partitionRow:Row:=⟨0,1,1,1,0,1,0,-2097152⟩
private structure Native (b:Inputs):Prop where
 no : ¬ b.Paid
 nn:(pt b.counts).Nonneg
 ec:charge.eval (pt b.counts)<=0
 dt:dent.eval (pt b.counts)<=0
 ht:b.counts.z<=b.counts.t
 hi:top.eval (pt b.counts)<=0
 reg:partitionRow.eval (pt b.counts)<=0
private theorem nativeFacts (b:Inputs) (unpaid : ¬ b.Paid):Native b:=by
 have deg:=(ue6 b.f.F b.q wY b.f.slope b.f.invariant (b.f.degree 0) b.f.quartic b.d b.red).2.1
 rw [b.f.fw] at deg
 change b.d.natDegree+4*1048575+(1048575-1)<=b.f.WF at deg
 have ht:b.counts.z<=b.counts.t:=by dsimp only [Inputs.counts];omega
 refine ⟨unpaid,?_,?_,?_,ht,?_,?_⟩
 ·obtain ⟨t,n,m,v,z,e,_,_⟩:=b.nonneg
  exact ⟨t,n,m,v,z,e,le_rfl⟩
 ·have ev:=uqZ b.window
  change exceptionalCount b.f+3*count b.f.k 3<=285962 at ev
  dsimp only [charge,Row.eval,pt,Inputs.counts]
  omega
 ·dsimp only [dent,Row.eval,pt]
  omega
 ·have:=b.window.weightCap
  dsimp only [top,Row.eval,pt,Inputs.counts]
  omega
 ·have nr:=uu8.nr_eq_aux (uu8.ugn b.f b.kcap).1
  dsimp only [partitionRow,Row.eval,pt,Inputs.counts]
  omega
private abbrev Ends (a:Bill) (q:ℕ):=
 Minor a.p a.d a.r q 0 0/\Minor a.p a.d a.r q (42*q) 0
private abbrev Total (a:Bill):=
 CheckedPlan a.p/\Four a.p/\ShortDataCheck a.p a.d/\Both a/\Ends a 1/\Ends a 2
private instance decideTotal (a:Bill):Decidable (Total a):=by
 unfold Total
 infer_instance
private theorem totalMiss {b:Inputs} (d:Native b) (a:Bill) (ok:Total a)
 (room:(flipRow a.r).eval (pt b.counts)<=0->(shortNeed a.p).eval (pt b.counts)<=0) :
 a.r.eval (pt b.counts)<=0:=by
 by_contra! pos
 obtain ⟨hp,z,data,price,v1,v2⟩:=ok
 have wd:=shortWidth hp.2.2.1 (show 0<=b.counts.t from d.nn.1) (room (flipBound pos))
 have ends:Ends a b.q:=b.hq.elim (fun h => h.symm ▸ v1) (fun h => h.symm ▸ v2)
 have de:=readShortData data
 unfold Ends at ends
 rw [<- de] at ends
 have lo:0 < shortMargin a.p b.q 0 b.counts:=by
  rw [<- shortEq]
  exact Row.promote d.nn pos ends.1.1 ends.1.2
 have hi:0 < shortMargin a.p b.q (42*b.q) b.counts:=by
  rw [<- shortEq]
  exact Row.promote d.nn pos ends.2.1 ends.2.2
 have hv:=(valid hp).1
 exact d.no (settle b b.window.weightCap (uqZ b.window) a hv (priced price b.hq)
  (shortFind hv z b b.window.weightCap wd (shortPos b.hq lo hi)))
private abbrev Read (p:Plan) (v:Data):=DataCheck p.b p.s p.r p.u p.x p.J v
private theorem passFrom {x:Counts} {p:Plan} {q:ℕ} (wd:Space p x)
 (l:0 < (corner p (inputs p) q (5*q) 0).eval (pt x))
 (r:0 < (corner p (inputs p) q (42*q) 0).eval (pt x))
 (t:0 < (corner p (inputs p) q (42*q) (37*q)).eval (pt x)) :
 p.Pass q x.t x.n x.m x.v x.e x.z:=by
 rw [corner_eq] at l r t
 exact ⟨wd,l,r,t⟩
private abbrev LastMinor (p:Plan) (d:Data) (r:Row) (q:ℕ):=
 let v:=corner p d q (42*q) (37*q)
 0 < v.t.toNat/\(Row.scale r.t.toNat v).Dominates (Row.scale v.t.toNat r)
private abbrev Triple (a:Bill) (r s:Row) (q:ℕ):=
 Minor a.p a.d r q (5*q) 0/\Minor a.p a.d s q (42*q) 0/\LastMinor a.p a.d a.r q
private abbrev Graded (a:Bill) (r s:Row):=
 CheckedPlan a.p/\Read a.p a.d/\Both a/\Triple a r s 1/\Triple a r s 2
private instance decideGraded (a:Bill) (r s:Row):Decidable (Graded a r s):=by
 unfold Graded
 infer_instance
private theorem gradedMiss {b:Inputs} (d:Native b) (a:Bill) (r s:Row) (ok:Graded a r s)
 (room:(flipRow a.r).eval (pt b.counts)<=0->(need a.p).eval (pt b.counts)<=0)
 (left:r.eval (pt b.counts)<=0->a.r.eval (pt b.counts)<=0)
 (right:s.eval (pt b.counts)<=0->a.r.eval (pt b.counts)<=0):a.r.eval (pt b.counts)<=0:=by
 by_contra! pos
 obtain ⟨hp,data,price,v1,v2⟩:=ok
 have hq:=b.hq
 have endpts:Triple a r s b.q:=hq.elim (fun h => h.symm ▸ v1) (fun h => h.symm ▸ v2)
 have de:inputs a.p=a.d:=readAll _ _ _ _ _ _ _ data
 unfold Triple at endpts
 rw [<- de] at endpts
 obtain ⟨hv,cap⟩:=valid hp
 have wd:=gradedWidth hv d.ht (room (flipBound pos))
 have le:0 < r.eval (pt b.counts):=lt_of_not_ge (fun h => (not_le_of_gt pos) (left h))
 have ri:0 < s.eval (pt b.counts):=lt_of_not_ge (fun h => (not_le_of_gt pos) (right h))
 have pass:=passFrom (q:=b.q) wd (Row.promote d.nn le endpts.1.1 endpts.1.2)
  (Row.promote d.nn ri endpts.2.1.1 endpts.2.1.2)
  (Row.promote d.nn pos endpts.2.2.1 endpts.2.2.2)
 have pr:=priced price hq
 unfold Price at pr
 rw [<- cap] at pr
 have ev:=uqZ b.window
 have paid:=a.p.pay hv (wit a) hq pr b.f b.window b.kcap b.window.weightCap (by omega)
  b.d b.red b.S b.P b.Az b.native b.gap pass
 rw [cap] at paid
 exact d.no paid
private theorem plainMiss {b:Inputs} (d:Native b) (a:Bill) (ok:Graded a a.r a.r)
 (room:(flipRow a.r).eval (pt b.counts)<=0->(need a.p).eval (pt b.counts)<=0) :
 a.r.eval (pt b.counts)<=0:=gradedMiss d a a.r a.r ok room id id
private def gapAt (x:Counts):ℤ:=x.t+4*x.n+2*x.m-2*x.v-235920
private theorem gapUpper (b:Inputs) {z:K} (hz:z ∈ b.S) :
 G_val b.f.WF b.f.k (b.Az z)<=gapAt b.counts:=by
 obtain ⟨d⟩:=b.native z hz
 have gp:=ucb.gap_native d.D
 rw [d.weight,d.orders,d.fitSet] at gp
 obtain ⟨n,m,_,v⟩:=ucg.ueQ d b.kcap
 obtain ⟨a,c,_,_⟩:=d.D.a_le_n
 have all:=d.D.u9z
 have forced:=ucg.u7M d b.kcap
 have many:1476740<=d.D.Az.card:=d.D.hAz_card
 dsimp only [gapAt,Inputs.counts]
 omega
private theorem gapLower {b:Inputs} (d:Native b):0<=gapAt b.counts:=by
 by_cases h:b.S.Nonempty
 ·obtain ⟨z,hz⟩:=h
  apply le_trans _ (gapUpper b hz)
  obtain ⟨u⟩:=b.native z hz
  rw [<- u.fitSet,<- u.weight,<- u.orders,gap_native]
  have h1:=u.D.uAZT
  have h2:=u.D.hWF_lo
  norm_num [wY] at h1 h2
  clear * - h1 h2
  omega
 ·have emp:=Finset.not_nonempty_iff_eq_empty.mp h
  exfalso
  apply d.no
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_,fun i => i.elim0,?_⟩ <;> simp [emp]
private structure Step where
 hi:ℕ
 T:ℕ
 fst:CapWitness
 snd:ℕ
private structure Cover where
 p:Plan
 d:Data
 r:Row
 slope:ℕ
 steps:List Step
private def Step.plan (s:Step) (p:Plan):Plan:={p with T:=s.T}
private def Step.bill (s:Step) (p:Plan):=p.s*s.hi+2*p.x*285962-1
private def Step.atQ (s:Step) (q:ℕ):=if q=1 then s.fst else {s.fst with Ch:=s.snd}
private abbrev Step.price (s:Step) (p:Plan) (q:ℕ):=
 uhe.allowance p.b (p.J+4*p.s) p.W (s.bill p) q ((s.T+p.s*42)*q)
  (5936200000000000000*q) (s.atQ q)=true
private def lineAt (c:Cover) (lo:ℕ):=Row.mix c.slope (flipRow (band lo)) c.r
private abbrev GoodStep (c:Cover) (lo:ℕ) (s:Step):=
 c.p.T<=s.T/\c.p.s*s.hi+2*c.p.x*285962<=s.bill c.p+1/\
 s.price c.p 1/\s.price c.p 2/\
 Corners (s.plan c.p) c.d (lineAt c lo) 1/\Corners (s.plan c.p) c.d (lineAt c lo) 2
private def verify (c:Cover) (lo:ℕ):List Step->Bool
 | [] => decide (82300<=lo)
 | s::ss => decide (GoodStep c lo s) && verify c s.hi ss
private theorem chooseStep (c:Cover) (b:Inputs) {lo:ℕ} {ss:List Step}
 (h:verify c lo ss=true) (low:(lo:ℤ)<=gapAt b.counts) (lt:lo < 82300) :
 ∃ l s,GoodStep c l s/\(l:ℤ) ≤ gapAt b.counts/\
  ∀ z ∈ b.S,G_val b.f.WF b.f.k (b.Az z) ≤ (s.hi:ℤ):=by
 induction ss generalizing lo with
 | nil =>
  simp only [verify,decide_eq_true_eq] at h
  omega
 | cons s ss ih =>
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases last:82300<=s.hi
  ·refine ⟨lo,s,h.1,low,?_⟩
   intro z hz
   have g:=b.gap z hz
   omega
  by_cases inside:gapAt b.counts<=(s.hi:ℤ)
  ·exact ⟨lo,s,h.1,low,fun z hz => (gapUpper b hz).trans inside⟩
  exact ih h.2 (by omega) (by omega)
private theorem stepped {p:Plan} {s:Step} (hp:p.Valid) (h:p.T<=s.T) :
 (s.plan p).Valid:=
 ⟨hp.base,hp.depth,hp.degree,hp.room,hp.refundEq,hp.seed.trans h,
  hp.deficit,hp.weightCap,hp.tailL,hp.tailU⟩
private abbrev Verified (c:Cover):=
 CheckedPlan c.p/\Read c.p c.d/\verify c 0 c.steps=true
private instance decideVerified (c:Cover):Decidable (Verified c):=by
 unfold Verified
 infer_instance
private theorem gapMiss {b:Inputs} (d:Native b) (c:Cover) (ok:Verified c)
 (room:(need c.p).eval (pt b.counts)<=0):c.r.eval (pt b.counts)<=0:=by
 by_contra! pos
 obtain ⟨p,data,proof⟩:=ok
 obtain ⟨hp,cap⟩:=valid p
 obtain ⟨lo,s,⟨time,limit,p1,p2,cs1,cs2⟩,low,gap⟩:=
  chooseStep c b proof (by simpa only [Nat.cast_zero] using gapLower d) (by decide)
 have positiveLine:0 < (lineAt c lo).eval (pt b.counts):=by
  rw [lineAt,Row.atMix]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg _) ?_) pos
  dsimp only [flipRow,band,Row.eval,pt]
  unfold gapAt at low
  omega
 have hq:=b.hq
 have endpts:Corners (s.plan c.p) c.d (lineAt c lo) b.q:=
  hq.elim (fun h => h.symm ▸ cs1) (fun h => h.symm ▸ cs2)
 have de:inputs (s.plan c.p)=c.d:=readAll _ _ _ _ _ _ _ data
 rw [<- de] at endpts
 have wd:=gradedWidth hp d.ht room
 have pass:=passFrom (x:=b.counts) (p:=s.plan c.p) (q:=b.q) wd
  (Row.promote d.nn positiveLine endpts.1.1 endpts.1.2)
  (Row.promote d.nn positiveLine endpts.2.1.1 endpts.2.1.2)
  (Row.promote d.nn positiveLine endpts.2.2.1 endpts.2.2.2)
 have pr:s.price c.p b.q:=hq.elim (fun h => h.symm ▸ p1) (fun h => h.symm ▸ p2)
 unfold Step.price at pr
 rw [<- cap] at pr
 have ev:=uqZ b.window
 have paid:=(s.plan c.p).payMarked (stepped hp time) s.hi (s.bill c.p) limit s.atQ hq pr
  b.f b.window b.kcap b.window.weightCap (by omega) b.d b.red b.S b.P b.Az b.native gap wd
  (markPass (Int.natCast_nonneg (udc b.f).card) pass)
 have rate:(s.plan c.p).cap=5936200000000000000:=cap
 rw [rate] at paid
 exact d.no paid
private def starter:Bill:=
 ⟨⟨7971,4263,431,1792,0,22451,430793407,43583377687,350844899,5936200000000000000,153007841583,0,0⟩,
  ⟨true,1340,13282521908,210,108,428057,13770018801,27050443557,0,0⟩,47217009418,
  ⟨100000000000000,271897467305533,135938835321159,-134037276091267,0,-108159040,0,-32736482327837723788⟩,
  ⟨![86637518,1061643420042,0,1113212570982616684,16835929302969156822244,0,0,0],
   ![86598016,1060922023124,0,1112456132332269188,16820738425640417690390,0,0,0],
   (211389186590,1453332824704122,211350537698,1452982253004578),
   (211389186590,1453332824704122,211291669376,1452440660303375),
   (211389186590,1453332824704122,211232809579,1451899203490672),
   (237560296613,1699696838484612,237391351211,1698085128787915),
   (330601012638,2658838378260090,330315812131,2655768063245995)⟩⟩
private theorem starterChecked:Total starter:=by decide +kernel
private def flat41:Bill:=
 ⟨⟨7971,4263,431,1792,0,23740,430789545,43583377687,350844899,5936200000000000000,175312424315,0,0⟩,
  ⟨true,1340,13282521908,210,108,428057,13770018801,27050443557,0,0⟩,47217009418,
  ⟨100000000000000,255676074230583,127828735284202,-121024507601279,0,-89774318,0,-31729148485117841633⟩,
  ⟨![92133169,1188570975538,0,1246305620774229595,19910644270718227539700,0,0,0],
   ![92092378,1187792336066,0,1245489159018315911,19893401747465541285683,0,0,0],
   (211389186590,1453332824704122,211350537698,1452982253004578),
   (211389186590,1453332824704122,211291669376,1452440660303375),
   (211389186590,1453332824704122,211232809579,1451899203490672),
   (237560296613,1699696838484612,237391351211,1698085128787915),
   (330601012638,2658838378260090,330315812131,2655768063245995)⟩⟩
private theorem flat41Checked:Total flat41:=by decide +kernel
private def h0:Bill:=
 ⟨⟨5728,3031,1389,1483,2,16984,602955564,31206673303,250595147,5936200000000000000,253745216975,12132,121438294⟩,
  ⟨true,957,11034402771,181,137,428028,9841461121,20873766740,0,0⟩,36827911017,
  ⟨100000000000000,234139669970453,117058154430566,-111184218087825,-8926589364817,19551843796,0,-28911414447258597180⟩,
  ⟨![51490028,515273585584,4643244216,540302921983474992,6746288020615864525516,90071385424654326474,85898858907880,7037999143336],
   ![51460921,514853652255,4638650735,539862590462853660,6739136533461654158420,89960391489775475035,85793006728685,7028717248385],
   (77801639800,383358488948402,77781593691,383228544844423),
   (77801639800,383358488948402,77751468248,383029713656842),
   (77861925725,383756490931960,77781593691,383228544844423),
   (125510529817,732093435240158,125399768390,731234615513310),
   (129161806362,761344334166486,129009741671,760144592158583)⟩⟩
private theorem h0Checked:Graded h0 h0.r h0.r:=by decide +kernel
private def h2:Bill:=
 ⟨⟨5691,3014,1383,470,1,16874,607728346,30825718267,248624123,5936200000000000000,249471909637,6030,59965335⟩,
  ⟨true,950,10839740822,182,138,428027,9764225156,20601868826,0,0⟩,36322732444,
  ⟨100000000000000,234113283733297,117044883330899,-113306365091480,-8934399812458,9926002116,0,-28908872004385600136⟩,
  ⟨![50869688,505835462913,4565566511,530406343876093718,6580420676829135319293,87997264701066666341,83920821134359,6881451827745],
   ![50840759,505420698271,4561024413,529971432110617719,6573401827961865578731,87888198182036455071,83816807084131,6872325236821],
   (76354854894,373878047801410,76335073805,373750593796252),
   (76354854894,373878047801410,76305314739,373555424207331),
   (76384628357,374073350779003,76305314739,373555424207331),
   (123293186160,714877026253335,123183735268,714033412077887),
   (91012868739,473442278274680,90891176133,472595798473515)⟩⟩
private theorem h2Checked:Graded h2 h2.r h2.r:=by decide +kernel
private def h25:Bill:=
 ⟨⟨3614,2607,1204,632,3,10941,698490470,22841454203,216271871,5936200000000000000,115581629926,15660,106143508⟩,
  ⟨true,826,11074614862,132,149,428016,8496313737,19568831447,0,0⟩,34890598167,
  ⟨100000000000000,216630993047978,108297292296673,-106154476073576,-11919916885864,23241410494,0,-28086490686133752720⟩,
  ⟨![28531265,193263654926,2954755768,202651399780657971,1688152599292276213778,37937694902291664700,36180245265440,3852262407752],
   ![28509897,193047638694,2951357544,202424890602291366,1685644953400132152129,37880137043668523156,36125353753168,3846356294440],
   (24733133039,83989031833062,24726093206,83954604461009),
   (24733133039,83989031833062,24710650345,83886532931722),
   (24779506775,84193550978876,24741541280,84022713669860),
   (47114914517,196356194003794,47057426767,196036744862301),
   (35539087683,135005420712558,35472530530,134669668282432)⟩⟩
private theorem h25Checked:Graded h25 h25.r h25.r:=by decide +kernel
private def h4:Bill:=
 ⟨⟨4126,2873,1349,699,2,12523,635920612,25595609735,237591747,5936200000000000000,164679862990,11500,88552882⟩,
  ⟨true,908,11143609477,147,139,428026,9331795040,20473307365,0,0⟩,36281814605,
  ⟨100000000000000,217724764837102,108846506197814,-106093106076132,-11476173380157,15673887525,0,-28192334664495173254⟩,
  ⟨![35987714,277024423878,3954415156,290480833580518052,2755254570991346706908,57884106489507611162,55202646458088,5681505459500],
   ![35963700,276749660860,3950288092,290192724001390660,2751631970872535775320,57805055398806477902,55127257380000,5673600756252],
   (35848120245,137411234877502,35838820613,137360447792008),
   (35848120245,137411234877502,35819242371,137262665202630),
   (35887304728,137607010425230,35838820613,137360447792008),
   (67499499499,317251991729701,67426471697,316794314367934),
   (50943074874,218041662084651,50858761265,217561809471136)⟩⟩
private theorem h4Checked:Graded h4 h4.r h4.r:=by decide +kernel
private def p111:Bill:=
 ⟨⟨3842,2926,1357,536,2,11678,624480253,24970663063,241953647,5936200000000000000,155100289435,11712,85547383⟩,
  ⟨true,924,10798065609,148,137,428028,9502720444,20298688901,0,0⟩,35847113783,
  ⟨100000000000000,213114567903157,106540256901477,-104832711405223,-12533808039721,12639528598,0,-27954396444101076876⟩,
  ⟨![34178594,249563550931,4177287807,261686050422732760,2343709341713858329475,57561290014572440943,54894784999747,6112417989601],
   ![34155213,249307440681,4173007069,261417499668617175,2340502470503648155575,57482612528217601725,54819752218231,6104067694725],
   (30932134492,113712854243513,30924332103,113670864388557),
   (30932134492,113712854243513,30906131836,113584516188460),
   (30968562101,113885744613109,30924332103,113670864388557),
   (61029325176,277242258041124,60960949078,276828200084792),
   (41532368240,166784288656777,41457736075,166387944579150)⟩⟩
private theorem p111Checked:Graded p111 p111.r p111.r:=by decide +kernel
private def p77:Bill:=
 ⟨⟨4593,2510,1119,854,331,13698,381959290,25353491043,395879843,5936200000000000000,137074106819,1880742,16370910464⟩,
  ⟨true,1511,10963570578,148,91,428074,15534426736,26495900162,0,0⟩,45225683889,
  ⟨100000000000000,231626618981588,115798831967072,-110058896117656,-9166343196406,1937571907892,0,-28830613961097939571⟩,
  ⟨![34391340,278698823865,2637117695,292236576081706170,2951108330994115492365,41348957747411960795,39433481354655,3310243168545],
   ![34367603,278420546143,2633967645,291944781066327823,2947267377188186115863,41287137610241681025,39374525013835,3304972083205],
   (41133755091,163832390029918,41121034484,163765151234692),
   (41133755091,163832390029918,41101131012,163659292075833),
   (47999897945,201480698365725,47941733187,201155176263573),
   (66559570143,313583537770277,66487091365,313129246744205),
   (59970113268,272153336694772,59878407150,271596447913185)⟩⟩
private theorem p77Checked:Graded p77 p77.r p77.r:=by decide +kernel
private def p95:Bill:=
 ⟨⟨5277,3033,1413,1922,1,15776,603941008,29967586891,250187823,5936200000000000000,236268738411,6068,57069540⟩,
  ⟨true,956,11150703497,172,136,428029,9825467753,20974074098,0,0⟩,37036520054,
  ⟨100000000000000,229171532280272,114573187775108,-112393647540911,-9616595742437,9340910966,0,-28683215180056603526⟩,
  ⟨![47859530,450082987733,4652440273,471945696295115382,5517742411359460374390,84361505865612072276,80453488256129,7056590509281],
   ![47831623,449700964270,4647840728,471545116108629958,5511614147082834595732,84256172257479356030,80353034190296,7047290228280],
   (64859400288,300724110361007,64842955395,300621484025806),
   (64859400288,300724110361007,64815548418,300452621021398),
   (64886820853,300893093082470,64815548418,300452621021398),
   (109656964359,609078037284806,109555946732,608331020849754),
   (128761899645,758074153694865,128610129858,756878170294358)⟩⟩
private theorem p95Checked:Graded p95 p95.r p95.r:=by decide +kernel
private def p42:Bill:=
 ⟨⟨5145,2770,1310,1189,1,15409,661036479,28222650683,228542923,5936200000000000000,199574286385,5542,50376780⟩,
  ⟨true,873,10946879240,165,146,428019,8977267604,19922049692,0,0⟩,35356567988,
  ⟨100000000000000,231190416856494,115582311141546,-109085339901454,-8991993393529,11163823826,0,-28890892649177169167⟩,
  ⟨![42693405,388051029470,3544239930,406900549106810750,4612954865420467572975,62414166087384922965,59522850964500,4909657883130],
   ![42666917,387703606124,3540403480,406536249729791517,4607579699632041295709,62329900392875387740,59442488849120,4902573239720],
   (57148889615,254020276213495,57132830030,253925927862885),
   (57148889615,254020276213495,57108166940,253779329518500),
   (57173565766,254166984509300,57108166940,253779329518500),
   (94225473120,499246361777025,94134012104,498602046349577),
   (90402253060,471830177217140,90282107019,470990847222415)⟩⟩
private theorem p42Checked:Graded p42 p42.r p42.r:=by decide +kernel
private def h26:Bill:=
 ⟨⟨4743,2962,1405,891,2,14266,616926166,27865783759,244916447,5936200000000000000,203837116190,11856,102154267⟩,
  ⟨true,936,11146258023,160,137,428028,9618862992,20763023863,0,0⟩,36717717956,
  ⟨100000000000000,224477206479807,112224682167911,-108281253225062,-10385766286989,17356632861,0,-28463128397720283604⟩,
  ⟨![42265988,364068656659,4333351203,381753229070846670,4072492405709295951987,71553035397976235940,68238366377203,6418778115205],
   ![42239875,363738126117,4328964481,381406643067555783,4067625927402193914921,71460174500612780124,68149807227543,6410115799521],
   (50176505832,213955911390369,50163668565,213880438066707),
   (50176505832,213955911390369,50139961017,213747217676028),
   (50223951751,214222610768375,50163668565,213880438066707),
   (89346988367,462185511976084,89258956647,461578628894796),
   (73660256034,356427273421092,73553874057,355739971491451)⟩⟩
private theorem h26Checked:Graded h26 h26.r h26.r:=by decide +kernel
private def p172:Bill:=
 ⟨⟨5636,2919,1364,1278,3,16760,624466567,30378313675,241949471,5936200000000000000,238926782050,17532,172576270⟩,
  ⟨true,924,10801171661,180,141,428024,9502666172,20301740681,0,0⟩,35853254793,
  ⟨100000000000000,234214011918737,117095162498497,-110318446682774,-8711678412466,31584050565,0,-28981246169682877418⟩,
  ⟨![48933740,481471304120,4147384040,504858701311066080,6205107425440080601260,79234828849360498550,75564301960760,6054145450360],
   ![48905305,481069261783,4143123759,504437129833492732,6198381289393561057380,79133887461849542983,75468036648365,6045854942561],
   (72878986174,351488673580170,72859408705,351365166339187),
   (72878986174,351488673580170,72830770194,351179785614546),
   (72964961800,352045401265970,72888053053,351550612858492),
   (117389008940,670645077230870,117282981598,669840378048935),
   (114261782125,646340223619620,114121617880,645278985784662)⟩⟩
private theorem p172Checked:Graded p172 p172.r p172.r:=by decide +kernel
private def evolvev8p1f1k60:Bill:=
 ⟨⟨9599,5272,420,2152,0,28700,348320338,53122919031,433885599,5936200000000000000,256878749890,0,0⟩,
  ⟨true,1656,15887239570,214,93,428072,17024146196,32909288614,0,0⟩,57307654030,
  ⟨100000000000000,254197695639094,127091117933150,-120564584599813,0,-111177955,0,-31726594633344267757⟩,
  ⟨![137429031,2147113732150,0,2251409431674911650,43500075995509793953270,0,0,0],
   ![137379244,2145959356984,0,2250198982928190412,43469102197646226472306,0,0,0],
   (376862101224,3141184221943902,376806662396,3140570123893134),
   (376862101224,3141184221943902,376719354495,3139598770736092),
   (376862101224,3141184221943902,376632057137,3138627619962478),
   (414469552014,3567388335842262,414224626067,3564577175804918),
   (589207515188,5735948633445358,588787516670,5730475949142142)⟩⟩
private theorem evolvev8p1f1k60Checked:Total evolvev8p1f1k60:=by decide +kernel
private def evolvev9p1f1km15:Bill:=
 ⟨⟨9583,5305,453,2156,0,28825,346151793,53228920759,436601499,5936200000000000000,281263844366,0,0⟩,
  ⟨true,1667,15918912446,214,93,428072,17130589537,33047404831,0,0⟩,57530664996,
  ⟨100000000000000,252402497584387,126193546188997,-119349770680359,0,-120244632,0,-31743848160476470793⟩,
  ⟨![138864831,2179318962730,0,2285179025485437865,44346368791352541250435,0,0,0],
   ![138814787,2178153116194,0,2283956548149052502,44314945069600731076694,0,0,0],
   (377285941221,3145839827961033,377230866704,3145228211969222),
   (377285941221,3145839827961033,377143269517,3144254033838008),
   (377285941221,3145839827961033,377055682939,3143280059017670),
   (418064885706,3608467297676670,417818530975,3605631776039980),
   (590848546015,5754897249167885,590427557944,5749409049595450)⟩⟩
private theorem evolvev9p1f1km15Checked:Total evolvev9p1f1km15:=by decide +kernel
private def sweep14d30:Bill:=
 ⟨⟨5409,3179,1257,1890,0,16158,577561528,31026019943,261631699,5936200000000000000,230100079273,0,0⟩,
  ⟨true,999,11093020238,179,132,428033,10273935078,21364858164,0,0⟩,37593856541,
  ⟨100000000000000,228481857166582,114228646390214,-112201198389086,-9841147502640,195700474,0,-28615876697715079241⟩,
  ⟨![51377541,496730913588,5357044960,520859536063777251,6253435668350387402248,99693776058827234075,95075496584120,8516364120440],
   ![51348668,496323390535,5351991939,520432217650038526,6246710395453186892975,99574486284314724438,94961732866147,8505655083541],
   (71054854225,339722984868105,71037735315,339612116455785),
   (71054854225,339722984868105,71008401733,339426157254050),
   (71054854225,339722984868105,70979074508,339240266809627),
   (112964531449,632147491658705,112861586705,631379855124130),
   (137873263120,828537246118245,137714106645,827257022572962)⟩⟩
private theorem sweep14d30Checked:Graded sweep14d30 sweep14d30.r sweep14d30.r:=by decide +kernel
private def sweep24d60:Bill:=
 ⟨⟨8211,4558,376,1853,0,24631,402912220,45667053447,375123399,5936200000000000000,170827939188,0,0⟩,
  ⟨true,1432,13786281559,212,103,428062,14721423510,28505607917,0,0⟩,49651639758,
  ⟨100000000000000,253121654042135,126551834584286,-119989872694985,0,-86914370,0,-31731971915975078173⟩,
  ⟨![101897290,1367068409590,0,1433473533281155023,23773032194327686051285,0,0,0],
   ![101854428,1366214203982,0,1432577834779151579,23753347853288232753434,0,0,0],
   (237844255810,1700421084343352,237803867413,1700036215025778),
   (237844255810,1700421084343352,237739409551,1699421741434725),
   (237844255810,1700421084343352,237674960804,1698807417511972),
   (262731049278,1942286904824832,262550297176,1940505051087100),
   (372967211615,3115803660473125,372657387238,3112339474647328)⟩⟩
private theorem sweep24d60Checked:Total sweep24d60:=by decide +kernel
private def sweep25d100:Bill:=
 ⟨⟨9462,5255,434,2140,0,28356,349449128,52637446639,432486499,5936200000000000000,261336510155,0,0⟩,
  ⟨true,1651,15815952413,213,93,428072,16969310104,32783165365,0,0⟩,57082824652,
  ⟨100000000000000,253384522635110,126684428851867,-120218131498383,0,-116160450,0,-31729090393037798063⟩,
  ⟨![135222701,2088771105150,0,2190232818415348955,41817577537806475018800,0,0,0],
   ![135173326,2087637931398,0,2189044600938748931,41787510894461482646463,0,0,0],
   (364086334323,2999945842547512,364032713342,2999356868744623),
   (364086334323,2999945842547512,363947082069,2998416089448900),
   (364086334323,2999945842547512,363861461305,2997475509004475),
   (402248424996,3427384298427710,402008309030,3424656070307215),
   (571445844773,5503611150662892,571034060320,5498303101413470)⟩⟩
private theorem sweep25d100Checked:Total sweep25d100:=by decide +kernel
private def sweep34d85:Bill:=
 ⟨⟨5736,3186,1319,1273,0,17130,576290354,31906530415,262207799,5936200000000000000,258791545960,0,0⟩,
  ⟨true,1002,10747396269,190,133,428032,10296543349,21041842466,0,0⟩,36936522690,
  ⟨100000000000000,230707502482502,115342174378015,-109718570931745,-9303068287594,201156681,0,-28780522739254345086⟩,
  ⟨![54587932,554490569211,5392505187,581424861665492694,7354247758341983345739,105869597549017575708,100965224646531,8591610793221],
   ![54558059,554050731597,5387429889,580963659014251895,7346634346372946371065,105744534539395194180,100845955137159,8580830858145],
   (81128451237,405232478212316,81108744996,405101258963500),
   (81128451237,405232478212316,81077274645,404891673728635),
   (81128451237,405232478212316,81045810665,404682161569140),
   (128196724860,750283085415345,128084607276,749409540667913),
   (126368628211,735786423304759,126218029301,734612906116180)⟩⟩
private theorem sweep34d85Checked:Graded sweep34d85 sweep34d85.r sweep34d85.r:=by decide +kernel
private def sweep41d140:Bill:=
 ⟨⟨9904,5335,410,2209,0,29429,344201723,54325723439,439070499,5936200000000000000,259395549725,0,0⟩,
  ⟨true,1676,16323207207,213,92,428073,17227319789,33548429844,0,0⟩,58484351988,
  ⟨100000000000000,256219591324832,128102267383720,-121657925507101,0,-108061994,0,-31730144214282488680⟩,
  ⟨![142792653,2285225652166,0,2396230120013644255,47462976916059979539760,0,0,0],
   ![142741885,2284021938550,0,2394967936208413390,47429902062802520963515,0,0,0],
   (407744158480,3489421067297570,407684668755,3488748070637095),
   (407744158480,3489421067297570,407593231424,3487701648228922),
   (407744158480,3489421067297570,407501804762,3486655437130963),
   (446138483225,3936588910170160,445881278487,3933562607693943),
   (635808517611,6355688549878758,635367191690,6349783241063955)⟩⟩
private theorem sweep41d140Checked:Total sweep41d140:=by decide +kernel
private def sweep41d60:Bill:=
 ⟨⟨9904,5335,410,2209,0,29509,344201486,54325723439,439070499,5936200000000000000,261062101325,0,0⟩,
  ⟨true,1676,16323207207,213,92,428073,17227319789,33548429844,0,0⟩,58484351988,
  ⟨100000000000000,255455877270078,127720433150824,-121048457597394,0,-107030072,0,-31727740132559710284⟩,
  ⟨![143219493,2297804413566,0,2409419893610160255,47851673188349231101560,0,0,0],
   ![143168645,2296596208590,0,2408153000277544150,47818393622309310474355,0,0,0],
   (407744158480,3489421067297570,407684668755,3488748070637095),
   (407744158480,3489421067297570,407593231424,3487701648228922),
   (407744158480,3489421067297570,407501804762,3486655437130963),
   (446138483225,3936588910170160,445881278487,3933562607693943),
   (635808517611,6355688549878758,635367191690,6349783241063955)⟩⟩
private theorem sweep41d60Checked:Total sweep41d60:=by decide +kernel
private def sweep41d70:Bill:=
 ⟨⟨9904,5335,410,2209,0,29499,344201515,54325723439,439070499,5936200000000000000,260853638875,0,0⟩,
  ⟨true,1676,16323207207,213,92,428073,17227319789,33548429844,0,0⟩,58484351988,
  ⟨100000000000000,255551092442580,127768037895199,-121124442308944,0,-107158726,0,-31727783451128056137⟩,
  ⟨![143166138,2296230200966,0,2407769213775426380,47802970704626420864460,0,0,0],
   ![143115300,2295022557760,0,2406502909500734680,47769716768900014506550,0,0,0],
   (407744158480,3489421067297570,407684668755,3488748070637095),
   (407744158480,3489421067297570,407593231424,3487701648228922),
   (407744158480,3489421067297570,407501804762,3486655437130963),
   (446138483225,3936588910170160,445881278487,3933562607693943),
   (635808517611,6355688549878758,635367191690,6349783241063955)⟩⟩
private theorem sweep41d70Checked:Total sweep41d70:=by decide +kernel
private def sweep45d20:Bill:=
 ⟨⟨9802,5414,403,2125,0,29199,339177184,54373518143,445572199,5936200000000000000,256348601041,0,0⟩,
  ⟨true,1701,16337542669,213,91,428074,17482096482,33817541999,0,0⟩,58895188042,
  ⟨100000000000000,255149351616128,127567069569123,-121457631296238,0,-111892198,0,-31725213467678561525⟩,
  ⟨![143447702,2281789260094,0,2392626798353984667,47040343201699171230319,0,0,0],
   ![143396848,2280587315182,0,2391366469169903907,47007502019282066094448,0,0,0],
   (403040885932,3435398516248383,402983211963,3434744183619387),
   (403040885932,3435398516248383,402891738700,3433704025550942),
   (403040885932,3435398516248383,402800276264,3432664079713351),
   (440791875065,3872177725598100,440536657453,3869188044670340),
   (621913080932,6160320450179758,621477326030,6154543435760335)⟩⟩
private theorem sweep45d20Checked:Total sweep45d20:=by decide +kernel
private def sweep50d45:Bill:=
 ⟨⟨5661,3158,1283,1215,0,16891,581393508,31544572727,259903399,5936200000000000000,246069159094,0,0⟩,
  ⟨true,993,11092597434,182,133,428032,10206218310,21296718592,0,0⟩,37491436771,
  ⟨100000000000000,230751207526615,115363858349547,-109885040497162,-9351814199748,194576718,0,-28764805565424567516⟩,
  ⟨![53353382,534827637402,5251596100,560806805657148206,6998454898359775899858,101709971850241468810,96998292242320,8293582517220],
   ![53323860,534398391844,5246609618,560356709569438144,6991121292068746626904,101588639877370789825,96882580930668,8283084311502],
   (78249769785,386174802367752,78230609738,386048595296278),
   (78249769785,386174802367752,78199845426,385846249754475),
   (78249769785,386174802367752,78169087429,385643975698472),
   (122934080955,709224284291495,122825072525,708386953530751),
   (120304822365,688713296880687,120158973452,687595970407234)⟩⟩
private theorem sweep50d45Checked:Graded sweep50d45 sweep50d45.r sweep50d45.r:=by decide +kernel
private def sweep53d70:Bill:=
 ⟨⟨10014,5358,397,2205,0,29738,342722068,54756127967,440963399,5936200000000000000,255301575749,0,0⟩,
  ⟨true,1683,16375660391,214,92,428073,17301508759,33675071998,0,0⟩,58700542632,
  ⟨100000000000000,256484864786355,128234988409305,-121687345310547,0,-103846503,0,-31732023163011858068⟩,
  ⟨![145002350,2343841574890,0,2457693303787016270,49186218327834198036230,0,0,0],
   ![144951181,2342617181322,0,2456409435503818179,49152242662495487149734,0,0,0],
   (419272875190,3621829006906625,419211888589,3621133860631637),
   (419272875190,3621829006906625,419118939982,3620059451280104),
   (419272875190,3621829006906625,419026002090,3618985256507161),
   (457025971310,4065629868280952,456764608504,4062529542010772),
   (650321877430,6551671317532520,649873985848,6545631159339793)⟩⟩
private theorem sweep53d70Checked:Total sweep53d70:=by decide +kernel
private def sweep54d60:Bill:=
 ⟨⟨6016,3215,1290,1330,0,17849,571095919,32878381919,264594499,5936200000000000000,267683149145,0,0⟩,
  ⟨true,1011,10681295472,197,133,428032,10390096561,21069294881,0,0⟩,36944652768,
  ⟨100000000000000,233639454443016,116808618267366,-110883110840318,-9009514477263,196019142,0,-28881877440821263593⟩,
  ⟨![57396675,604487429700,5541077416,633850314346869375,8325426437078690404500,113048280691651557140,107811357367744,8908666569560],
   ![57365967,604020605804,5535909304,633360814558159592,8317057074523938164699,112916719929902662364,107685891112720,8897589582840],
   (90833001456,471226025727100,90810978119,471075317988085),
   (90833001456,471226025727100,90777467760,470842671484620),
   (90833001456,471226025727100,90743963830,470610102322025),
   (139427800041,840467263240610,139309136275,839515569648965),
   (141105680101,854273646040570,140943996424,852963422101532)⟩⟩
private theorem sweep54d60Checked:Graded sweep54d60 sweep54d60.r sweep54d60.r:=by decide +kernel
private def tightgater34d110:Bill:=
 ⟨⟨5736,3186,1319,1273,0,17105,576290431,31906530415,262207799,5936200000000000000,257806846510,0,0⟩,
  ⟨true,1002,10747396269,190,133,428032,10296543349,21041842466,0,0⟩,36936522690,
  ⟨100000000000,231049375111,115514671855,-109989164762,-9315456653,0,0,-28776311047169326⟩,
  ⟨![54508269,553000013934,5392503594,579861902792796462,7324932923745308148111,105728202500510735181,100830379691700,8591605716330],
   ![54478421,552561002460,5387428296,579401566411226525,7317342816281925323085,105603272546675640660,100711237074336,8580825784440],
   (81128451237,405232478212316,81108744996,405101258963500),
   (81128451237,405232478212316,81077274645,404891673728635),
   (81128451237,405232478212316,81045810665,404682161569140),
   (128196724860,750283085415345,128084607276,749409540667913),
   (126368628211,735786423304759,126218029301,734612906116180)⟩⟩
private def tightgater34d110Lo:Row:=⟨100000000000000,231044751144438,115510781451220,-109995792571106,-9316032434378,200781434,0,-28771157294144972585⟩
private def tightgater34d110Hi:Row:=⟨100000000000000,231046330211648,115512360518385,-109988521438145,-9316667961247,1779848554,0,-28774080617595042028⟩
private theorem tightgater34d110Checked:Graded tightgater34d110 tightgater34d110Lo tightgater34d110Hi:=by decide +kernel
private def tightgater35d45:Bill:=
 ⟨⟨5900,3273,1354,1304,0,17660,560990693,32798842847,269367899,5936200000000000000,282527974973,0,0⟩,
  ⟨true,1029,10655405758,197,131,428034,10577145854,21230454460,0,0⟩,37173447128,
  ⟨100000000000,230232515551,115106693388,-109277273885,-9268953951,0,0,-28793388194478361⟩,
  ⟨![57813284,605088286691,5846363793,634480355620026354,8270474749158042740526,118295836760420147236,112815822531581,9569037947201],
   ![57782533,604621982704,5841007528,633991400996065420,8262158982390321213872,118159896325882775610,112686179490248,9557350575880],
   (88201916774,453015709017426,88181056946,452872932047930),
   (88201916774,453015709017426,88147796074,452645133858802),
   (88201916774,453015709017426,88114541747,452417412887584),
   (139254475265,837834284127170,139135996150,836885325877826),
   (137155793490,820727147481970,136996745713,819453437173458)⟩⟩
private def tightgater35d45Lo:Row:=⟨100000000000000,230227668037937,115102613445193,-109284298073599,-9269558875035,212703339,0,-28787959554617859134⟩
private def tightgater35d45Hi:Row:=⟨100000000000000,230229324889265,115104270296473,-109276606447003,-9270226209346,1869554570,0,-28791091648511773837⟩
private theorem tightgater35d45Checked:Graded tightgater35d45 tightgater35d45Lo tightgater35d45Hi:=by decide +kernel
private def tightgaterv10p0f1k24:Bill:=
 ⟨⟨4801,3079,1205,882,0,14411,596299458,28576033383,253401699,5936200000000000000,188036193970,0,0⟩,
  ⟨true,968,10951302629,167,134,428031,9951388477,20900593954,0,0⟩,36826596749,
  ⟨100000000000,223819203710,111897413039,-108483427915,-10686042928,0,0,-28381733748771651⟩,
  ⟨![44381754,388107341490,4867313220,406959587288260104,4401047893858236495270,81408516153289319610,77637295751400,7494444937980],
   ![44355028,387762741732,4862573100,406598248660330764,4395893700438461937804,81306290540758236030,77539805703360,7484715051660],
   (53096264459,230952421304290,53083253755,230873772231032),
   (53096264459,230952421304290,53058432579,230731880658851),
   (53096264459,230952421304290,53033617560,230590048193870),
   (87488863539,448550498392920,87402064825,447957134642715),
   (77392628054,380578856876722,77282348779,379855370745411)⟩⟩
private def tightgaterv10p0f1k24Lo:Row:=⟨100000000000000,223814483834432,111893454509200,-108488871976589,-10686650483574,187498280,0,-28376118897072610421⟩
private def tightgaterv10p0f1k24Hi:Row:=⟨100000000000000,223816083073312,111895053748044,-108483118332663,-10687331394243,1786737089,0,-28379520782646461422⟩
private theorem tightgaterv10p0f1k24Checked:Graded tightgaterv10p0f1k24 tightgaterv10p0f1k24Lo tightgaterv10p0f1k24Hi:=by decide +kernel
private def evolvev1p1f1k50:Bill:=
 ⟨⟨9402,5227,435,2124,0,28225,351322231,52327798031,430182099,5936200000000000000,259824722945,0,0⟩,
  ⟨true,1642,15649379415,214,94,428071,16879033128,32526315391,0,0⟩,56614262601,
  ⟨100000000000000,252886438510882,126435351663867,-119848746929561,0,-115369479,0,-31734126167400440329⟩,
  ⟨![133890651,2058524577150,0,2158517070499531425,41021110168278243369075,0,0,0],
   ![133841519,2057402355714,0,2157340337345762302,40991473773339266187496,0,0,0],
   (357486148385,2927652516896641,357433227482,2927074603630458),
   (357486148385,2927652516896641,357348606527,2926150668096801),
   (357486148385,2927652516896641,357263996025,2925226929100450),
   (395293617455,3348571414510921,395056275330,3345890362069575),
   (560844215603,5367528520695853,560437505630,5362318904927167)⟩⟩
private theorem evolvev1p1f1k50Checked:Total evolvev1p1f1k50:=by decide +kernel
private def evolvev4p0f1k16:Bill:=
 ⟨⟨5673,3222,1286,4579,0,16922,569860378,32517075031,265170599,5936200000000000000,251343262149,0,0⟩,
  ⟨true,1013,10895703807,191,132,428033,10412651776,21306258431,0,0⟩,37407301570,
  ⟨100000000000000,230139311212084,115057934816999,-152401502482776,-9523849135849,200428033,0,-28711433897454880995⟩,
  ⟨![54534368,549256523825,5577345903,575936571628563198,7214893291879284959517,108387354776550419985,103366347904071,8986500533505],
   ![54504559,548820033631,5572155261,575478878998656775,7207396406973083960035,108260189734520212899,103245073737939,8975351032341],
   (79846867647,396746402658284,79827768420,396619098986242),
   (79846867647,396746402658284,79796406312,396411775736803),
   (79846867647,396746402658284,79765050647,396204525576756),
   (125522487744,728529809443082,125411996802,727675675170198),
   (291072849925,2319415427803551,290813004596,2316660511038434)⟩⟩
private theorem evolvev4p0f1k16Checked:Graded evolvev4p0f1k16 evolvev4p0f1k16.r evolvev4p0f1k16.r:=by decide +kernel
private def uCeS38:Bill:=
 ⟨⟨5661,3158,1283,1215,0,16912,581393442,31544572727,259903399,5936200000000000000,246864893656,0,0⟩,
  ⟨true,993,11092597434,182,133,428032,10206218310,21296718592,0,0⟩,37491436771,
  ⟨100000000000000,230464630425707,115220584660243,-109652991771406,-9340199531512,194883320,0,-28768555777896759803⟩,
  ⟨![53419711,536053447861,5251597679,562092159754476430,7022267045532272629762,101825645621781384503,97108607452529,8293587505281],
   ![53390168,535623515821,5246611197,561641343838969526,7014914300517954160990,101704203836268881397,96992791415281,8283089296405],
   (78249769785,386174802367752,78230609738,386048595296278),
   (78249769785,386174802367752,78199845426,385846249754475),
   (78249769785,386174802367752,78169087429,385643975698472),
   (122934080955,709224284291495,122825072525,708386953530751),
   (120304822365,688713296880687,120158973452,687595970407234)⟩⟩
private theorem uCeS38Checked:Graded uCeS38 uCeS38.r uCeS38.r:=by decide +kernel
private def ggaph20:Cover:=
 ⟨⟨3764,2876,1333,1655,2,11439,635266573,24722564983,237838647,5936200000000000000,146582869119,11512,82423049⟩,
  ⟨![32907160,235524769480,3966813594,246965337845220280,2167707925024763721600,53562932420879147981,51081649836016,5705269134250],
   ![32884218,235278357306,3962677906,246706956249295200,2164683444592699232250,53488390978589391125,51010561497860,5697339642750],
   (29156808176,105128043462619,29149327730,105088520556535),
   (29156808176,105128043462619,29131815216,105007059649353),
   (29191859767,105291151875721,29149327730,105088520556535),
   (57622246037,256801505399173,57556434810,256410545909385),
   (66031283926,308033162686809,65932289736,307416722519835)⟩,
  ⟨99892362452660,212554799627065,106259914912096,-112455699829986,-12577112034327,0,0,-27911393953613509342⟩,107637547340,
  [⟨2500,17043998903,⟨true,33,10987794888,144,3254,424911,348151363,11333849099,0,0⟩,22494718247⟩,
   ⟨5000,9422045502,⟨true,61,11064632614,143,1789,426376,629877708,11692413170,0,0⟩,23070983216⟩,
   ⟨7500,6510245835,⟨true,88,10912016992,145,1251,426914,911645202,11821565042,0,0⟩,23188403213⟩,
   ⟨10000,4973317094,⟨true,115,10763554176,147,964,427201,1193402898,11954859922,0,0⟩,23314114126⟩,
   ⟨12500,4023515403,⟨true,143,10690827458,148,780,427385,1475137166,12163867472,0,0⟩,23591262092⟩,
   ⟨15000,3378278605,⟨true,170,11142552562,142,659,427506,1756887496,12897342906,0,0⟩,24917337795⟩,
   ⟨17500,2911406255,⟨true,198,10912016992,145,569,427596,2038626008,12948545848,0,0⟩,24878874422⟩,
   ⟨20000,2557886920,⟨true,225,11064632614,143,503,427662,2320376031,13382911493,0,0⟩,25606730700⟩,
   ⟨22500,2280931010,⟨true,253,10763554176,147,450,427715,2602118124,13363575148,0,0⟩,25427186964⟩,
   ⟨25000,2058080113,⟨true,280,11064632614,143,408,427757,2883864503,13946399965,0,0⟩,26451963409⟩,
   ⟨27500,1874897209,⟨true,307,10912016992,145,374,427791,3165614718,14075534558,0,0⟩,26569357487⟩,
   ⟨30000,1721659783,⟨true,335,11142552562,142,344,427821,3447352361,14587807771,0,0⟩,27453035092⟩,
   ⟨32500,1591573132,⟨true,362,10987794888,144,320,427845,3729102760,14714800496,0,0⟩,27566145342⟩,
   ⟨35000,1479764867,⟨true,390,11221577758,141,298,427867,4010840288,15230320894,0,0⟩,28456317374⟩,
   ⟨37500,1382631054,⟨true,417,11142552562,142,280,427885,4292588953,15433044363,0,0⟩,28720889979⟩,
   ⟨40000,1297464320,⟨true,445,10837277149,146,264,427901,4574335283,15409515280,0,0⟩,28532958649⟩,
   ⟨42500,1222178122,⟨true,472,10837277149,146,250,427915,4856083231,15691263228,0,0⟩,28955580571⟩,
   ⟨45000,1155148895,⟨true,499,11142552562,142,237,427928,5137824745,16278280155,0,0⟩,29988743667⟩,
   ⟨47500,1095089919,⟨true,527,10763554176,147,226,427939,5419574459,16181031483,0,0⟩,29653371467⟩,
   ⟨50000,1040965825,⟨true,554,10690827458,148,216,427949,5701323007,16390053313,0,0⟩,29930540852⟩,
   ⟨52500,991939908,⟨true,582,10987794888,144,206,427959,5983058387,16968756123,0,0⟩,30947078783⟩,
   ⟨55000,947322891,⟨true,609,10763554176,147,198,427967,6264809868,17026266892,0,0⟩,30921224581⟩,
   ⟨57500,906546683,⟨true,637,10837277149,146,190,427975,6546550816,17381730813,0,0⟩,31491281948⟩,
   ⟨60000,869134644,⟨true,664,10912016992,145,183,427982,6828297181,17738217021,0,0⟩,32063381181⟩,
   ⟨62500,834687899,⟨true,691,11221577758,141,176,427989,7110034329,18329514935,0,0⟩,33105108435⟩,
   ⟨65000,802867317,⟨true,719,11142552562,142,170,427995,7391779527,18532234937,0,0⟩,33369675840⟩,
   ⟨67500,773383048,⟨true,746,10837277149,146,165,428000,7673534749,18508714746,0,0⟩,33181757847⟩,
   ⟨70000,745987629,⟨true,774,11221577758,141,159,428006,7955264806,19174745412,0,0⟩,34372954152⟩,
   ⟨72500,720465866,⟨true,801,10763554176,147,155,428010,8237025444,18998482468,0,0⟩,33879547945⟩,
   ⟨75000,696632369,⟨true,829,11064632614,143,150,428015,8518760918,19581296380,0,0⟩,34904308032⟩,
   ⟨77500,674324955,⟨true,856,10912016992,145,146,428019,8800510366,19710430206,0,0⟩,35021700959⟩,
   ⟨80000,653401364,⟨true,883,10987794888,144,142,428023,9082254547,20067952283,0,0⟩,35595873023⟩,
   ⟨81200,643812525,⟨true,897,11064632614,143,140,428025,9217488162,20280023624,0,0⟩,35952398897⟩,
   ⟨82300,635266573,⟨true,909,10690827458,148,139,428026,9341469380,20030199686,0,0⟩,35390760413⟩]⟩
private theorem ggaph20Checked:Verified ggaph20:=by decide +kernel
private def ggaph8:Cover:=
 ⟨⟨3329,2655,1227,398,2,10146,687772699,22176913327,219650347,5936200000000000000,110127746546,10628,68048434⟩,
  ⟨![26945359,172457035872,3120956704,180834100626252735,1416411854519133426720,37548498068971205640,35809078304544,4143851585760],
   ![26924594,172256823195,3117432191,180624162659490104,1414213584279295289355,37491384477095020451,35754610477987,4137613196865],
   (20819402895,67393055169720,20813632635,67365335476650),
   (20819402895,67393055169720,20799482159,67306514009657),
   (20847727786,67510848517200,20813632635,67365335476650),
   (42188139186,169504419229100,42134626560,169217935549125),
   (26874584248,93732098513592,26818287545,93473392628945)⟩,
  ⟨99904233416562,209801327684850,104880949083441,-103552677040796,-13090846156461,0,0,-27811779808034820451⟩,95766583438,
  [⟨2500,18175689669,⟨true,31,10591932233,134,3456,424709,326480873,10916315954,0,0⟩,21670482346⟩,
   ⟨5000,10117328626,⟨true,56,11002472242,129,1943,426222,586599090,11586974180,0,0⟩,22881739690⟩,
   ⟨7500,7009932407,⟨true,82,10591932233,134,1339,426826,846671773,11436506854,0,0⟩,22450768697⟩,
   ⟨10000,5362633171,⟨true,107,10917837840,130,1032,427133,1106776970,12022517658,0,0⟩,23492737705⟩,
   ⟨12500,4342234246,⟨true,132,10834495567,131,841,427324,1366878891,12199277306,0,0⟩,23716206041⟩,
   ⟨15000,3648114995,⟨true,158,10834495567,131,706,427459,1626961231,12459359646,0,0⟩,24106329552⟩,
   ⟨17500,3145290084,⟨true,183,11002472242,129,612,427553,1887060077,12887435167,0,0⟩,24832431171⟩,
   ⟨20000,2764282605,⟨true,208,10752416055,132,541,427624,2147159943,12897478846,0,0⟩,24722468595⟩,
   ⟨22500,2465617214,⟨true,234,10752416055,132,483,427682,2407246555,13157565458,0,0⟩,25112598513⟩,
   ⟨25000,2225184746,⟨true,259,10834495567,131,438,427727,2667343634,13499742049,0,0⟩,25666903156⟩,
   ⟨27500,2027475193,⟨true,284,10834495567,131,401,427764,2927440697,13759839112,0,0⟩,26057048751⟩,
   ⟨30000,1862035095,⟨true,310,10752416055,132,369,427796,3187529999,13937848902,0,0⟩,26283023679⟩,
   ⟨32500,1721551694,⟨true,335,10591932233,134,343,427822,3447628713,14037463794,0,0⟩,26352204107⟩,
   ⟨35000,1600777852,⟨true,360,10834495567,131,320,427845,3707721798,14540120213,0,0⟩,27227470402⟩,
   ⟨37500,1495839810,⟨true,386,10591932233,134,300,427865,3967814726,14557649807,0,0⟩,27132483125⟩,
   ⟨40000,1403810513,⟨true,411,11088429056,128,282,427883,4227903090,15314234994,0,0⟩,28515609318⟩,
   ⟨42500,1322447416,⟨true,436,11002472242,129,267,427898,4488001024,15488376114,0,0⟩,28733842590⟩,
   ⟨45000,1249998543,⟨true,461,10591932233,134,254,427911,4748102903,15337937984,0,0⟩,28302915392⟩,
   ⟨47500,1185075829,⟨true,487,10834495567,131,241,427924,5008188980,15840587395,0,0⟩,29178171175⟩,
   ⟨50000,1126562315,⟨true,512,10834495567,131,230,427935,5268283866,16100682281,0,0⟩,29568313504⟩,
   ⟨52500,1073554269,⟨true,537,10917837840,130,220,427945,5528378295,16444118983,0,0⟩,30125139693⟩,
   ⟨55000,1025310715,⟨true,563,10671570821,133,211,427954,5788474089,16457947758,0,0⟩,30022749346⟩,
   ⟨57500,981215350,⟨true,588,11175739522,127,202,427963,6048558943,17222201313,0,0⟩,31421214029⟩,
   ⟨60000,940756030,⟨true,613,10752416055,132,195,427970,6308662330,17058981233,0,0⟩,30964722176⟩,
   ⟨62500,903501133,⟨true,639,10591932233,134,188,427977,6568757209,17158592290,0,0⟩,31033896850⟩,
   ⟨65000,869083441,⟨true,664,11002472242,129,181,427984,6828843579,17829218669,0,0⟩,32245106423⟩,
   ⟨67500,837191471,⟨true,689,11002472242,129,175,427990,7088938000,18089313090,0,0⟩,32635248055⟩,
   ⟨70000,807557200,⟨true,715,11175739522,127,169,427996,7349025129,18522667499,0,0⟩,33371913308⟩,
   ⟨72500,779948630,⟨true,740,11002472242,129,164,428001,7609122738,18609497828,0,0⟩,33415525162⟩,
   ⟨75000,754164770,⟨true,765,11175739522,127,159,428006,7869214271,19042856641,0,0⟩,34152197021⟩,
   ⟨77500,730031332,⟨true,791,10671570821,133,155,428010,8129318715,18798792384,0,0⟩,33534016285⟩,
   ⟨80000,707393902,⟨true,816,11175739522,127,150,428015,8389398701,19563041071,0,0⟩,34932473667⟩,
   ⟨81200,697019078,⟨true,828,10591932233,134,149,428016,8514262779,19104097860,0,0⟩,33952155205⟩,
   ⟨82300,687772699,⟨true,839,10752416055,132,147,428018,8628699170,19379018073,0,0⟩,34444777435⟩]⟩
private theorem ggaph8Checked:Verified ggaph8:=by decide +kernel
private def ggapp185:Cover:=
 ⟨⟨3844,2896,1333,1390,2,11650,630907127,25000744903,239484647,5936200000000000000,150377932116,11592,84334705⟩,
  ⟨![33747122,245434383706,4050134192,257356310037120894,2296724379766463619364,55626550762661388148,53049671753616,5865608416816],
   ![33723889,245181106182,4045940784,257090729607890115,2293565849691563255330,55549865296009672060,52976538712304,5857512341840],
   (30733800946,112626126591344,30725961030,112584204793880),
   (30733800946,112626126591344,30707892386,112498653100748),
   (30769965197,112797422694706,30725961030,112584204793880),
   (59976311157,270877638177588,59908734980,270470777556260),
   (61456230771,279825499102014,61361459456,279250181741140)⟩,
  ⟨99892962653388,213850243386485,106907953621752,-109536416281555,-12435131750263,0,0,-27941815116840936427⟩,107037346612,
  [⟨2500,16947791014,⟨true,33,11111410347,144,3254,424911,350126628,11459439823,0,0⟩,22744912593⟩,
   ⟨5000,9363514565,⟨true,61,11189112517,143,1789,426376,633813609,11820828974,0,0⟩,23325847405⟩,
   ⟨7500,6468605213,⟨true,89,10666953933,150,1238,426927,917513213,11582369994,0,0⟩,22707079642⟩,
   ⟨10000,4940878362,⟨true,116,10811101959,148,956,427209,1201235989,12010240796,0,0⟩,23420959858⟩,
   ⟨12500,3996962483,⟨true,144,10666953933,150,775,427390,1484934758,12149791539,0,0⟩,23558211960⟩,
   ⟨15000,3355811077,⟨true,171,10811101959,148,656,427509,1768649481,12577654288,0,0⟩,24272080096⟩,
   ⟨17500,2891936347,⟨true,199,11189112517,143,566,427599,2052345333,13239360698,0,0⟩,25453644991⟩,
   ⟨20000,2540723224,⟨true,227,11034779931,145,499,427666,2336047296,13368730075,0,0⟩,25570532763⟩,
   ⟨22500,2265565709,⟨true,254,11034779931,145,448,427717,2619758295,13652441074,0,0⟩,25996099261⟩,
   ⟨25000,2044186770,⟨true,282,10738544228,149,406,427759,2903462685,13639909761,0,0⟩,25829184440⟩,
   ⟨27500,1862217689,⟨true,310,10811101959,148,371,427794,3187163483,13996168290,0,0⟩,26399851099⟩,
   ⟨30000,1709991452,⟨true,337,10666953933,150,343,427822,3470874617,14135731398,0,0⟩,26537121748⟩,
   ⟨32500,1580772878,⟨true,365,10811101959,148,318,427847,3754574927,14563579734,0,0⟩,27250968266⟩,
   ⟨35000,1469707590,⟨true,392,11034779931,145,297,427868,4038279817,15070962596,0,0⟩,28123881545⟩,
   ⟨37500,1373225077,⟨true,420,10738544228,149,279,427886,4321987146,15058434222,0,0⟩,27956971132⟩,
   ⟨40000,1288628661,⟨true,448,11189112517,143,262,427903,4605681365,15792696730,0,0⟩,29283649039⟩,
   ⟨42500,1213847888,⟨true,475,10666953933,150,249,427916,4889398727,15554255508,0,0⟩,28664907913⟩,
   ⟨45000,1147270397,⟨true,503,10811101959,148,236,427929,5173098850,15982103657,0,0⟩,29378754150⟩,
   ⟨47500,1087614789,⟨true,530,10738544228,149,225,427940,5456807230,16193254306,0,0⟩,29659201257⟩,
   ⟨50000,1033856180,⟨true,558,11189112517,143,214,427951,5740501024,16927516389,0,0⟩,30985878527⟩,
   ⟨52500,985161123,⟨true,586,10959199247,146,205,427960,6024208378,16981310473,0,0⟩,30951613018⟩,
   ⟨55000,940845520,⟨true,613,10811101959,148,197,427968,6307918533,17116923340,0,0⟩,31080983675⟩,
   ⟨57500,900345028,⟨true,641,10959199247,146,189,427976,6591618082,17548720177,0,0⟩,31802727574⟩,
   ⟨60000,863186928,⟨true,669,10884646871,147,182,427983,6875323084,17757872803,0,0⟩,32079180325⟩,
   ⟨62500,828973458,⟨true,696,10666953933,150,176,427989,7159035528,17823892309,0,0⟩,32069363114⟩,
   ⟨65000,797368740,⟨true,724,11189112517,143,169,427996,7442722632,18629737997,0,0⟩,33539210939⟩,
   ⟨67500,768084414,⟨true,751,10959199247,146,164,428001,7726436551,18683538646,0,0⟩,33504955278⟩,
   ⟨70000,740874893,⟨true,779,10811101959,148,159,428006,8010143842,18819148649,0,0⟩,33634321638⟩,
   ⟨72500,715526807,⟨true,807,10884646871,147,154,428011,8293844504,19176394223,0,0⟩,34206962455⟩,
   ⟨75000,691855170,⟨true,834,10666953933,150,150,428015,8577558573,19242415354,0,0⟩,34197147682⟩,
   ⟨77500,669699547,⟨true,862,11111410347,144,145,428020,8861246641,19970559836,0,0⟩,35511592613⟩,
   ⟨80000,648918386,⟨true,889,11189112517,143,141,428024,9144949442,20331964807,0,0⟩,36092551154⟩,
   ⟨81200,639394848,⟨true,903,10666953933,150,140,428025,9281144847,19946001628,0,0⟩,35252527094⟩,
   ⟨82300,630907127,⟨true,915,10884646871,147,138,428027,9405966275,20288515994,0,0⟩,35875145112⟩]⟩
private theorem ggapp185Checked:Verified ggapp185:=by decide +kernel
private def ggapp213:Cover:=
 ⟨⟨3802,2872,1322,2039,2,11530,636144811,24889518759,237509447,5936200000000000000,146430982975,11496,82808569⟩,
  ⟨![33122798,238508989858,3950289528,250094516484292962,2209588920232742244720,53708467656800752710,51220443139720,5673604881880],
   ![33099781,238260500742,3946165336,249833957059079811,2206520716360404910554,53633774473273175874,51149210089752,5665708427016],
   (29796083075,108094413448276,29788420657,108053819304488),
   (29796083075,108094413448276,29770708527,107970820780046),
   (29831534034,108260599374942,29788420657,108053819304488),
   (58241794374,260483808842502,58175524237,260088701864928),
   (77869100793,384476297144478,77759381175,383751966432772)⟩,
  ⟨99894422628515,213588311516298,106776808871813,-118865402608739,-12460467644350,0,0,-27936653548171704448⟩,105577371485,
  [⟨2500,17063270760,⟨true,33,11062010767,144,3254,424911,347757160,11407670775,0,0⟩,22642559018⟩,
   ⟨5000,9433163706,⟨true,60,11217813735,142,1818,426347,629134018,11844850601,0,0⟩,23376230242⟩,
   ⟨7500,6518662698,⟨true,88,10985721037,145,1251,426914,910466874,11894090759,0,0⟩,23334044130⟩,
   ⟨10000,4979864057,⟨true,115,10836255445,147,964,427201,1191832639,12025990932,0,0⟩,23457161593⟩,
   ⟨12500,4028870561,⟨true,143,10763037503,148,780,427385,1473175028,12234115379,0,0⟩,23732739293⟩,
   ⟨15000,3382808283,⟨true,170,11217813735,142,659,427506,1754533470,12970250053,0,0⟩,25064329419⟩,
   ⟨17500,2915311195,⟨true,197,10910476373,146,572,427593,2035894383,12944273604,0,0⟩,24871696066⟩,
   ⟨20000,2561348733,⟨true,225,11139367485,143,503,427662,2317238261,13454508594,0,0⟩,25751494106⟩,
   ⟨22500,2284018981,⟨true,252,11217813735,142,451,427714,2598594561,13814311144,0,0⟩,26330421056⟩,
   ⟨25000,2060881252,⟨true,280,11139367485,143,408,427757,2879943003,14017213336,0,0⟩,26595551219⟩,
   ⟨27500,1877454305,⟨true,307,10985721037,145,374,427791,3161301347,14144925232,0,0⟩,26710295839⟩,
   ⟨30000,1724007890,⟨true,334,11217813735,142,345,427820,3442655180,14658371763,0,0⟩,27596511984⟩,
   ⟨32500,1593750731,⟨true,362,11062010767,144,320,427845,3724005667,14783919282,0,0⟩,27706931780⟩,
   ⟨35000,1481789910,⟨true,389,11062010767,144,299,427866,4005360701,15065274316,0,0⟩,28128964330⟩,
   ⟨37500,1384527211,⟨true,417,11217813735,142,280,427885,4286708144,15502424727,0,0⟩,28862591431⟩,
   ⟨40000,1299243846,⟨true,444,11217813735,142,264,427901,4568062613,15783779196,0,0⟩,29284623134⟩,
   ⟨42500,1223855809,⟨true,471,11217813735,142,250,427915,4849418697,16065135280,0,0⟩,29706657260⟩,
   ⟨45000,1156737131,⟨true,499,11217813735,142,237,427928,5130768356,16346484939,0,0⟩,30128681749⟩,
   ⟨47500,1096595651,⟨true,526,11062010767,144,226,427939,5412126205,16472039820,0,0⟩,30239112586⟩,
   ⟨50000,1042398025,⟨true,553,10985721037,145,216,427949,5693482889,16677106774,0,0⟩,30508568152⟩,
   ⟨52500,993305365,⟨true,581,10690802352,149,207,427958,5974840380,16663545580,0,0⟩,30340767019⟩,
   ⟨55000,948627615,⟨true,608,11062010767,144,198,427967,6256186038,17316099653,0,0⟩,31505202336⟩,
   ⟨57500,907795808,⟨true,636,11139367485,143,190,427975,6537535133,17674805466,0,0⟩,32081939414⟩,
   ⟨60000,870332977,⟨true,663,11139367485,143,183,427982,6818889637,17956159970,0,0⟩,32503971171⟩,
   ⟨62500,835839217,⟨true,690,10836255445,147,177,427988,7100251523,17934409816,0,0⟩,32319789919⟩,
   ⟨65000,803975126,⟨true,718,10763037503,148,171,427994,7381605520,18142545871,0,0⟩,32595385030⟩,
   ⟨67500,774450757,⟨true,745,10985721037,145,165,428000,7662951628,18646575513,0,0⟩,33462771261⟩,
   ⟨70000,747017635,⟨true,773,10836255445,147,160,428005,7944308404,18778466697,0,0⟩,33585875241⟩,
   ⟨72500,721460912,⟨true,800,10985721037,145,155,428010,8225658607,19209282492,0,0⟩,34306831730⟩,
   ⟨75000,697594740,⟨true,827,10690802352,149,151,428014,8507022107,19195727307,0,0⟩,34139039609⟩,
   ⟨77500,675256953,⟨true,855,11062010767,144,146,428019,8788359820,19848273435,0,0⟩,35303463009⟩,
   ⟨80000,654304655,⟨true,882,11139367485,143,142,428023,9069712145,20206982478,0,0⟩,35880204933⟩,
   ⟨81200,644702465,⟨true,895,10690802352,149,141,428024,9204779174,19893484374,0,0⟩,35185675209⟩,
   ⟨82300,636144811,⟨true,907,10910476373,146,139,428026,9328566457,20236945678,0,0⟩,35810704176⟩]⟩
private theorem ggapp213Checked:Verified ggapp213:=by decide +kernel
private theorem unpack {x:Counts} (a z n m v c:ℤ)
 (h:(Row.mk a n m (-v) (-z) 0 0 (-c)).eval (pt x)<=0) :
 a*x.t-z*x.z+n*x.n+m*x.m-v*x.v<=c:=by
 dsimp only [Row.eval,pt] at h
 ring_nf at h ⊢
 omega
private theorem unpackFlat {x:Counts} (a n m v c:ℤ)
 (h:(Row.mk a n m (-v) 0 0 0 (-c)).eval (pt x)<=0) :
 a*x.t+n*x.n+m*x.m-v*x.v<=c:=by
 simpa only [zero_mul,sub_zero] using unpack a 0 n m v c h
structure Gates (t n0 n1 n3 tau : ℤ) : Prop where
 gG2evolvev1p1f1k50:100000000000*t+252886438510*n0+126435351663*n1-119848400820*n3<=31734159158836381
 gG2evolvev4p0f1k16:100000000000*t-9523849136*tau+230139311212*n0+115057934816*n1-152401502483*n3<=28711433897454881
 gG2evolvev8p1f1k60:100000000000*t+254197695639*n0+127091117933*n1-120564251066*n3<=31726626426027504
 gG2evolvev9p1f1km15:100000000000*t+252402497584*n0+126193546188*n1-119349409946*n3<=31743882545977161
 gG2sweep14d30:1000000000*t-98411476*tau+2284818571*n0+1142286463*n1-1122011984*n3<=286158766977151
 gG2sweep24d60:1000000000*t+2531224865*n0+1265526671*n1-1199890402*n3<=317337179106332
 gG2sweep25d100:1000000000*t+2533845226*n0+1266844288*n1-1202177829*n3<=317291236218222
 gG2sweep34d85:1000000000*t-93030683*tau+2307075024*n0+1153421743*n1-1097185710*n3<=287805227392544
 gG2sweep41d140:1000000000*t+2562195913*n0+1281022673*n1-1216576013*n3<=317301751267747
 gG2sweep41d60:1000000000*t+2554558772*n0+1277204331*n1-1210481363*n3<=317277707590900
 gG2sweep41d70:1000000000*t+2555510924*n0+1277680378*n1-1211241208*n3<=317278141062545
 gG2sweep45d20:1000000000*t+2551493516*n0+1275670695*n1-1214572956*n3<=317252454668264
 gG2sweep50d45:1000000000*t-93518142*tau+2307512075*n0+1153638583*n1-1098850405*n3<=287648055654246
 gG2sweep53d70:1000000000*t+2564848647*n0+1282349884*n1-1216870337*n3<=317320528744637
 gG2sweep54d60:1000000000*t-90095145*tau+2336394544*n0+1168086182*n1-1108831109*n3<=288818774408213
 gG2tightgater34d110:100000000000*t-9315456653*tau+231049375111*n0+115514671855*n1-109989164762*n3<=28776311047169326
 gG2tightgater35d45:100000000000*t-9268953951*tau+230232515551*n0+115106693388*n1-109277273885*n3<=28793388194478361
 gG2tightgaterv10p0f1k24:100000000000*t-10686042928*tau+223819203710*n0+111897413039*n1-108483427915*n3<=28381733748771651
 gflatsh41:999969963426*t+2556693033491*n0+1278257920250*n1-1210200005933*n3<=317300520912845526
 ggaph20:99892362452660*t-12577112034327*tau+212554799627065*n0+106259914912096*n1-112455699829986*n3<=27911393953613509342
 ggaph8:99904233416562*t-13090846156461*tau+209801327684850*n0+104880949083441*n1-103552677040796*n3<=27811779808034820451
 ggapp185:99892962653388*t-12435131750263*tau+213850243386485*n0+106907953621752*n1-109536416281555*n3<=27941815116840936427
 ggapp213:99894422628515*t-12460467644350*tau+213588311516298*n0+106776808871813*n1-118865402608739*n3<=27936653548171704448
 gplaneh0:100000000000000*t-8926589364817*tau+234139669970453*n0+117058154430566*n1-111184218087825*n3<=28911414447258597180
 gplaneh2:100000000000000*t-8934399812458*tau+234113283733297*n0+117044883330899*n1-113306365091480*n3<=28908872004385600136
 gplaneh25:100000000000000*t-11919916885864*tau+216630993047978*n0+108297292296673*n1-106154476073576*n3<=28086490686133752720
 gplaneh4:100000000000000*t-11476173380157*tau+217724764837102*n0+108846506197814*n1-106093106076132*n3<=28192334664495173254
 gplanep111:100000000000000*t-12533808039721*tau+213114567903157*n0+106540256901477*n1-104832711405223*n3<=27954396444101076876
 uCeS38 : -143842778889484-548264959*n3-46700998*tau+500000000*t+576102923*n1+1152323152*n0<=0
private theorem assemble {b:Inputs} (d:Native b) :
 Gates b.counts.t b.counts.n b.counts.m b.counts.v b.counts.z:=by
 have hstarter:=totalMiss d starter starterChecked
  (fun win => bound d.nn 1 (Row.combine 1 d.hi (Row.times 862 d.reg)) (by decide +kernel))
 have hflat41:=totalMiss d flat41 flat41Checked
  (fun win => bound d.nn 135938835321159 (Row.combine 117179369279931538 d.ec (Row.times 862 hstarter)) (by decide +kernel))
 have hsh:short41b.eval (pt b.counts)<=0:=
  bound d.nn 300000000000 (Row.combine 24507601279 d.ec (Row.times 3 hflat41)) (by decide +kernel)
 have hh0:=plainMiss d h0 h0Checked
  (fun win => bound d.nn 1000 (Row.combine 2774000 d.ec (Row.combine 3030000 d.dt (Row.times 3031 hsh))) (by decide +kernel))
 have hh2:=plainMiss d h2 h2Checked
  (fun win => bound d.nn 500 (Row.combine 1382000 d.ec (Row.combine 1506500 d.dt (Row.times 1507 hsh))) (by decide +kernel))
 have hh25:=plainMiss d h25 h25Checked
  (fun win => bound d.nn 1000 (Row.combine 2402000 d.ec (Row.combine 2606000 d.dt (Row.times 2607 hsh))) (by decide +kernel))
 have hh4:=plainMiss d h4 h4Checked
  (fun win => bound d.nn 1000 (Row.combine 2694000 d.ec (Row.combine 2872000 d.dt (Row.times 2873 hsh))) (by decide +kernel))
 have hp111:=plainMiss d p111 p111Checked
  (fun win => bound d.nn 500 (Row.combine 1355000 d.ec (Row.combine 1462500 d.dt (Row.times 1463 hsh))) (by decide +kernel))
 have hp77:=plainMiss d p77 p77Checked
  (fun win => bound d.nn 100 (Row.combine 157600 d.ec (Row.combine 250900 d.dt (Row.times 251 hsh))) (by decide +kernel))
 have hp95:=plainMiss d p95 p95Checked
  (fun win => bound d.nn 1000 (Row.combine 2824000 d.ec (Row.combine 3032000 d.dt (Row.times 3033 hsh))) (by decide +kernel))
 have hp42:=plainMiss d p42 p42Checked
  (fun win => bound d.nn 100 (Row.combine 261800 d.ec (Row.combine 276900 d.dt (Row.times 277 hsh))) (by decide +kernel))
 have hh26:=plainMiss d h26 h26Checked
  (fun win => bound d.nn 500 (Row.combine 1403000 d.ec (Row.combine 1480500 d.dt (Row.times 1481 hsh))) (by decide +kernel))
 have hp172:=plainMiss d p172 p172Checked
  (fun win => bound d.nn 1000 (Row.combine 2722000 d.ec (Row.combine 2918000 d.dt (Row.times 2919 hsh))) (by decide +kernel))
 have hevolvev8p1f1k60:=totalMiss d evolvev8p1f1k60 evolvev8p1f1k60Checked
  (fun win => bound d.nn 76307880015226446552069170
   (Row.combine 303185809066653778559883110830 d.dt (Row.combine 7361289319321771305006435180 hsh (Row.combine 33075982708734805 hp77 (Row.times 103656254732485828 win)))) (by decide +kernel))
 have hevolvev9p1f1km15:=totalMiss d evolvev9p1f1km15 evolvev9p1f1km15Checked
  (fun win => bound d.nn 235390705660604321242688884502702487774
   (Row.combine 1008839062857205566236420051015497297512226 d.dt
   (Row.combine 110059054220526873476109167971 hp77
   (Row.combine 510331298055866982114057798704 hevolvev8p1f1k60 (Row.times 610299607740765193884590339276 win)))) (by decide +kernel))
 have hsweep14d30:=plainMiss d sweep14d30 sweep14d30Checked
  (fun win => bound d.nn 21443500506485318398936300000000000000
   (Row.combine 26772937288683159813906432449 hp77 (Row.combine 223035711133648814196288769218 hp95 (Row.times 249808433987326909157011212304 win))) (by decide +kernel))
 have hsweep24d60:=totalMiss d sweep24d60 sweep24d60Checked
  (fun win => bound d.nn 111361692039271450977086154947845943190
   (Row.combine 396219766412172245834152448545052154056810 d.dt
   (Row.combine 43225499844640847865677957135 hp77
   (Row.combine 491858001107933746565582215460 hevolvev8p1f1k60 (Row.times 531120189671532479258408877248 win)))) (by decide +kernel))
 have hsweep25d100:=totalMiss d sweep25d100 sweep25d100Checked
  (fun win => bound d.nn 72673264017391045460790002
   (Row.combine 794477356495543908954539209998 d.dt (Row.combine 86673315571148133 hp77 (Row.times 78727815273552520 win))) (by decide +kernel))
 have hsweep34d85:=plainMiss d sweep34d85 sweep34d85Checked
  (fun win => bound d.nn 20038950984417582628148500000000000000
   (Row.combine 26189948506549547556434367535 hp77 (Row.combine 193667509575069722923990734454 hp42 (Row.times 219857257692109426304598820504 win))) (by decide +kernel))
 have hsweep41d140:=totalMiss d sweep41d140 sweep41d140Checked
  (fun win => bound d.nn 19218832091521913890326271892903840798
   (Row.combine 526511956014346705354921247628107096159202 d.dt
   (Row.combine 51163591246823988403853958828 hh0
   (Row.combine 7614332676521368879116566721 hp77 (Row.times 53512612174880975010282409810 win)))) (by decide +kernel))
 have hsweep41d60:=totalMiss d sweep41d60 sweep41d60Checked
  (fun win => bound d.nn 1541392049269434960151269953590378202
   (Row.combine 5979223164064994964549225730046409621798 d.dt
   (Row.combine 652301908836379596272063433 hp77
   (Row.combine 3671138340626762081377526906 hsweep41d140 (Row.times 4263632603901999033654496569 win)))) (by decide +kernel))
 have hsweep41d70:=totalMiss d sweep41d70 sweep41d70Checked
  (fun win => bound d.nn 32381298386818027779188536428766523458
   (Row.combine 125610489225306516324238152563571233476542 d.dt
   (Row.combine 13703446023552413064010686957 hp77
   (Row.combine 89880165175332497087217404110 hsweep41d140 (Row.times 102327182493647976807707917656 win)))) (by decide +kernel))
 have hsweep45d20:=totalMiss d sweep45d20 sweep45d20Checked
  (fun win => bound d.nn 7407420951762810421665163888472674358
   (Row.combine 28243229077005977758845891136111527325642 d.dt
   (Row.combine 3081188263612011426570571807 hp77
   (Row.combine 11569605827988430221630424448 hsweep41d140 (Row.times 14368287726620864242508320692 win)))) (by decide +kernel))
 have hsweep50d45:=plainMiss d sweep50d45 sweep50d45Checked
  (fun win => bound d.nn 1261246685283032487939700000000000000
   (Row.combine 9674205069668413185752939849 hp77 (Row.combine 44877388019047840448372284887 hsweep34d85 (Row.times 54551580476249400803800345339 win))) (by decide +kernel))
 have hsweep53d70:=totalMiss d sweep53d70 sweep53d70Checked
  (fun win => bound d.nn 26845274415741591403714822196502321712
   (Row.combine 1018336222228671775231343798877803497678288 d.dt
   (Row.combine 103864494358414365873877216806 hh0
   (Row.combine 9947318091090617493499699231 hp77 (Row.times 103628181774474108199149440900 win)))) (by decide +kernel))
 have hsweep54d60:=plainMiss d sweep54d60 sweep54d60Checked
  (fun win => bound d.nn 311198171330545422440911006305136053300000000000000
   (Row.combine 419523485882093365517897105890743641230447 hp77
   (Row.combine 931591519755230855342705650669999977208310 hp172
   (Row.combine 87524221287379105029792811975708015574810 hsweep41d70 (Row.times 1438636114942990020436171159426388582653034 win)))) (by decide +kernel))
 have htightgater34d110:=gradedMiss d tightgater34d110 tightgater34d110Lo tightgater34d110Hi tightgater34d110Checked
  (fun win => bound d.nn 2924197434913515927032200000000000
   (Row.combine 58208673068630211708783075 hp77 (Row.combine 51188737718648939033976886 hsweep34d85 (Row.times 109397381545304801607600690678 win))) (by decide +kernel))
  (fun h => bound d.nn 2457843709756 (Row.combine 8284093652033432534 d.ec (Row.combine 77808075600000000 hsh (Row.times 2457065629 h))) (by decide +kernel))
  (fun h => bound d.nn 7372583688969 (Row.combine 3509260397028048079 d.ec (Row.combine 138680196900000000 hsh (Row.times 7371196887 h))) (by decide +kernel))
 have htightgater35d45:=gradedMiss d tightgater35d45 tightgater35d45Lo tightgater35d45Hi tightgater35d45Checked
  (fun win => bound d.nn 8924757789382950805074800000000000
   (Row.combine 11891335388385106621560579 hp77 (Row.combine 101034082530499700360246882 hp42 (Row.times 112925328671306913152299410252 win))) (by decide +kernel))
  (fun h => bound d.nn 1313522747049 (Row.combine 4723732126860242117 d.ec (Row.combine 42206304900000000 hsh (Row.times 1313100684 h))) (by decide +kernel))
  (fun h => bound d.nn 38087189110581 (Row.combine 19933243182177991441 d.ec (Row.combine 726927458100000000 hsh (Row.times 38079919836 h))) (by decide +kernel))
 have htightgaterv10p0f1k24:=gradedMiss d tightgaterv10p0f1k24 tightgaterv10p0f1k24Lo tightgaterv10p0f1k24Hi tightgaterv10p0f1k24Checked
  (fun win => bound d.nn 83550551499625326728613411308785159400000000000
   (Row.combine 47501688210506349915553975176879530367 hh4
   (Row.combine 99245522186516397865614754377973514788 hp77
   (Row.combine 479180339284561529590165981421693428889 hh26 (Row.times 625926714176069281118067424842433386192406 win)))) (by decide +kernel))
  (fun h => bound d.nn 47719636472400 (Row.combine 136121886432432974029 d.ec (Row.combine 1187558940000000000 hsh (Row.times 47707760883 h))) (by decide +kernel))
  (fun h => bound d.nn 47714838755868 (Row.combine 24607075284530455403 d.ec (Row.combine 707787286800000000 hsh (Row.times 47707760883 h))) (by decide +kernel))
 have hevolvev1p1f1k50:=totalMiss d evolvev1p1f1k50 evolvev1p1f1k50Checked
  (fun win => bound d.nn 27342207837396362509395894471632454530
   (Row.combine 112455749650201332387812225805528367545470 d.dt
   (Row.combine 12268332882658563424516671245 hp77
   (Row.combine 550271953345577120283562549772 hsweep24d60 (Row.times 561415455309655296420576004800 win)))) (by decide +kernel))
 have hevolvev4p0f1k16:=plainMiss d evolvev4p0f1k16 evolvev4p0f1k16Checked
  (fun win => bound d.nn 16664883531065446270365200000000000000
   (Row.combine 22124635147492558728163086051 hp77 (Row.combine 266047638671596392931917985455 hsweep50d45 (Row.times 288172107170253641005618367854 win))) (by decide +kernel))
 have huCeS38:=plainMiss d uCeS38 uCeS38Checked
  (fun win => bound d.nn 415229022611365338868531665116004138600000000000
   (Row.combine 550347557916342333302172605317565882395 hp77
   (Row.combine 101853693635333586145694340862462344396 hevolvev8p1f1k60
   (Row.combine 3704111534742478401066920227799737591663386 htightgater35d45 (Row.times 4356308634003928206861398488663114658413 win)))) (by decide +kernel))
 have hggaph20:=gapMiss d ggaph20 ggaph20Checked
  (bound d.nn 250 (Row.combine 665500 d.ec (Row.combine 718750 d.dt (Row.times 719 hsh))) (by decide +kernel))
 have hggaph8:=gapMiss d ggaph8 ggaph8Checked
  (bound d.nn 200 (Row.combine 490000 d.ec (Row.combine 530800 d.dt (Row.times 531 hsh))) (by decide +kernel))
 have hggapp185:=gapMiss d ggapp185 ggapp185Checked
  (bound d.nn 125 (Row.combine 332750 d.ec (Row.combine 361875 d.dt (Row.times 362 hsh))) (by decide +kernel))
 have hggapp213:=gapMiss d ggapp213 ggapp213Checked
  (bound d.nn 125 (Row.combine 330000 d.ec (Row.combine 358875 d.dt (Row.times 359 hsh))) (by decide +kernel))
 constructor
 ·exact unpackFlat 100000000000 252886438510 126435351663 119848400820 31734159158836381
   (bound d.nn 100000000000000 (Row.combine 100000000000 hevolvev1p1f1k50 (Row.times 11536985366666666667 d.ec)) (by decide +kernel))
 ·exact unpack 100000000000 9523849136 230139311212 115057934816 152401502483 28711433897454881
   (bound d.nn 1000 (Row.times 1 hevolvev4p0f1k16) (by decide +kernel))
 ·exact unpackFlat 100000000000 254197695639 127091117933 120564251066 31726626426027504
   (bound d.nn 1000 (Row.combine 1 hevolvev8p1f1k60 (Row.times 111177955 d.ec)) (by decide +kernel))
 ·exact unpackFlat 100000000000 252402497584 126193546188 119349409946 31743882545977161
   (bound d.nn 50000000000000 (Row.combine 50000000000 hevolvev9p1f1km15 (Row.times 6012239316666666667 d.ec)) (by decide +kernel))
 ·exact unpack 1000000000 98411476 2284818571 1142286463 1122011984 286158766977151
   (bound d.nn 100000 (Row.times 1 hsweep14d30) (by decide +kernel))
 ·exact unpackFlat 1000000000 2531224865 1265526671 1199890402 317337179106332
   (bound d.nn 379655503752858 (Row.combine 2052472221734021963 d.ec (Row.times 3796580013 hsweep24d60)) (by decide +kernel))
 ·exact unpackFlat 1000000000 2533845226 1266844288 1202177829 317291236218222
   (bound d.nn 100000 (Row.combine 1 hsweep25d100 (Row.times 116199461 d.ec)) (by decide +kernel))
 ·exact unpack 1000000000 93030683 2307075024 1153421743 1097185710 287805227392544
   (bound d.nn 100000 (Row.times 1 hsweep34d85) (by decide +kernel))
 ·exact unpackFlat 1000000000 2562195913 1281022673 1216576013 317301751267747
   (bound d.nn 100000000000000 (Row.combine 1000000000 hsweep41d140 (Row.times 108069033666666667 d.ec)) (by decide +kernel))
 ·exact unpackFlat 1000000000 2554558772 1277204331 1210481363 317277707590900
   (bound d.nn 50000000000000 (Row.combine 500000000 hsweep41d60 (Row.times 53549565666666667 d.ec)) (by decide +kernel))
 ·exact unpackFlat 1000000000 2555510924 1277680378 1211241208 317278141062545
   (bound d.nn 100000 (Row.combine 1 hsweep41d70 (Row.times 107169648 d.ec)) (by decide +kernel))
 ·exact unpackFlat 1000000000 2551493516 1275670695 1214572956 317252454668264
   (bound d.nn 100000 (Row.combine 1 hsweep45d20 (Row.times 111898746 d.ec)) (by decide +kernel))
 ·exact unpack 1000000000 93518142 2307512075 1153638583 1098850405 287648055654246
   (bound d.nn 100000 (Row.times 1 hsweep50d45) (by decide +kernel))
 ·exact unpackFlat 1000000000 2564848647 1282349884 1216870337 317320528744637
   (bound d.nn 50000000000000 (Row.combine 500000000 hsweep53d70 (Row.times 51935091166666667 d.ec)) (by decide +kernel))
 ·exact unpack 1000000000 90095145 2336394544 1168086182 1108831109 288818774408213
   (bound d.nn 100000 (Row.times 1 hsweep54d60) (by decide +kernel))
 ·exact unpack 100000000000 9315456653 231049375111 115514671855 109989164762 28776311047169326
   (htightgater34d110)
 ·exact unpack 100000000000 9268953951 230232515551 115106693388 109277273885 28793388194478361
   (htightgater35d45)
 ·exact unpack 100000000000 10686042928 223819203710 111897413039 108483427915 28381733748771651
   (htightgaterv10p0f1k24)
 ·exact unpackFlat 999969963426 2556693033491 1278257920250 1210200005933 317300520912845526
   (bound d.nn 191743102926303 (Row.combine 1099593171031969414642 d.ec (Row.times 1917386880375 hflat41)) (by decide +kernel))
 ·exact unpack 99892362452660 12577112034327 212554799627065 106259914912096 112455699829986 27911393953613509342
   (hggaph20)
 ·exact unpack 99904233416562 13090846156461 209801327684850 104880949083441 103552677040796 27811779808034820451
   (hggaph8)
 ·exact unpack 99892962653388 12435131750263 213850243386485 106907953621752 109536416281555 27941815116840936427
   (hggapp185)
 ·exact unpack 99894422628515 12460467644350 213588311516298 106776808871813 118865402608739 27936653548171704448
   (hggapp213)
 ·exact unpack 100000000000000 8926589364817 234139669970453 117058154430566 111184218087825 28911414447258597180
   (bound d.nn 1 (Row.times 1 hh0) (by decide +kernel))
 ·exact unpack 100000000000000 8934399812458 234113283733297 117044883330899 113306365091480 28908872004385600136
   (bound d.nn 1 (Row.times 1 hh2) (by decide +kernel))
 ·exact unpack 100000000000000 11919916885864 216630993047978 108297292296673 106154476073576 28086490686133752720
   (bound d.nn 1 (Row.times 1 hh25) (by decide +kernel))
 ·exact unpack 100000000000000 11476173380157 217724764837102 108846506197814 106093106076132 28192334664495173254
   (bound d.nn 1 (Row.times 1 hh4) (by decide +kernel))
 ·exact unpack 100000000000000 12533808039721 213114567903157 106540256901477 104832711405223 27954396444101076876
   (bound d.nn 1 (Row.times 1 hp111) (by decide +kernel))
 ·have h:=unpack 500000000 46700998 1152323152 576102923 548264959 143842778889484 (x:=b.counts) (bound d.nn 200000 (Row.times 1 huCeS38) (by decide +kernel))
  clear * - h
  omega
theorem p6Gates77 (b:P6NewSharp77.Inputs) (unpaid : ¬ b.Paid) :
 Gates b.counts.t b.counts.n b.counts.m b.counts.v b.counts.z:=
 assemble (nativeFacts b unpaid)
theorem scalarGates77 (b:P6NewSharp77.Inputs) (unpaid : ¬ b.Paid)
 {x:ucl.Scalar77.Point} (eq:b.counts=scalarCounts x) :
 Gates x.x1 x.x4 x.x5 x.x6 x.z:=by
 have h:=p6Gates77 b unpaid
 rw [eq] at h
 exact h
end P6Gates77
end ProximityPrize.SubmissionBinaryLower
