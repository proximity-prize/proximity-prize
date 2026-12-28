import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option linter.all false
set_option Elab.async false
section
section UnitExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udR ubi ueS udC
open ucZ ucb ubQ
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
structure Profile where
 wf:ℤ
 tau:ℤ
 n0:ℤ
 n1:ℤ
 n3:ℤ
 e2:ℤ
 e1:ℤ
def Profile.counts (a:Profile):Fin 6→ℤ:=
 ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]
noncomputable def nativeProfile {u₀ u₁:BinaryIRSProfile.Index→ BinaryIRSProfile.Field} {q:ℕ} {f:Model u₀ u₁ q}
  {z:BinaryIRSProfile.Field} {P:BinaryIRSProfile.Field[X]} {Az:Finset BinaryIRSProfile.Index}
  (d:NativeAt f z P Az) (tau:ℕ):Profile:=
 ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,ucu.nativeExceptional d.D,(uui d.D).card⟩
def momentFormula (M:Fin 8→ℕ) (W T q h tau a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  tau*((T+1)*M 2-q*M 6-h*M 7)
def umU (M:Fin 8→ℕ) (T q h:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
end ProximityPrize.SubmissionBinaryLower.uoj
end UnitExteriorPlanDefs6412

section UnitZ45ExteriorCommon49
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
theorem uABE (M:Fin 8→ℕ) (q H h W T tau a k:ℤ):
  37*q*momentFormula M W (T-k*H) q h tau a =
   (42*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a +
   (H-5*q-h)*momentFormula M W (T-k*(42*q)) q 0 tau a +
   h*momentFormula M W (T-k*(42*q)) q (37*q) tau a:=by
 unfold momentFormula
 ring
private theorem uCB6 {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (mid:(f.F.coeff 1).coeff 2=0) (i:I) (hi:i∈exceptionalSites f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (tailDegree f i) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^(tailPower f i)*L:=by
 obtain ⟨ord,ex⟩:=(Finset.mem_filter.mp hi).2
 rcases ord with one | two
 ·obtain ⟨L,n,cap,eq⟩:=ukE f height i ex
  have h1:5-(2*f.k i-1)=tailDegree f i:=by simp[tailDegree,one]
  have h2:2*f.k i-1=tailPower f i:=by simp[tailPower,one]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
 ·obtain ⟨L,n,cap,eq⟩:=uCBW f height mid i two ex
  have h1:1=tailDegree f i:=by unfold tailDegree;rw[ite_eq_right (fun h=> by omega)]
  have h2:4=tailPower f i:=by unfold tailPower;rw[ite_eq_right (fun h=> by omega)]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
private theorem uCB5 {u₀ u₁:I→K} {q:ℕ} (p:Plan) (hr:p.r=0)
  (f:Model u₀ u₁ q) (T H:ℕ):
  (∑ r: ↥(regular f),Fintype.card (ubo.Tests (primary p f r.val) p.s p.b p.J (T+p.s*H))) =
   (∑ i: ↥(regularSites f),Fintype.card (ubo.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=> Fintype.card (ubo.Tests (primary p f i) p.s p.b p.J (T+p.s*H)))]
 rw[Finset.sum_coe_sort (regularSites f) (fun i:I=> Fintype.card (ubo.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)))]
 have sub:regular f ⊆ regularSites f:=fun i hi=> by
  obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
 calc
  _ = ∑ i∈regular f,Fintype.card (ubo.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):=by
   apply Finset.sum_congr rfl
   intro i hi
   obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
   simp[primaryTest,missed,hk,hreg]
  _=_:=by
   apply Finset.sum_subset sub
   intro i hi hnot
   obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp hi
   rcases h12 with h1 | h2
   ·have hm:missed p f i=0:=by simp[missed,h1,hreg,hr]
    rw[hm];simp[ubo.Tests,ubo.Slice]
   ·exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim
theorem uAiX {u₀ u₁:I→K} {q:ℕ}
  (p:Plan) (hr:p.r=0) (hs:1≤ p.s) (room:4≤ p.J+p.s) (old depthE:ℕ)
  (f:Model u₀ u₁ q)
  (mid:(f.F.coeff 1).coeff 2=0) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (hH:mixed q f.F≤ q*p.seed) (wf:wY-1≤ f.WF)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (jetFactor: ∀ u:Global K wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed),
   (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤ p.J →
   u0J f.F rho depthE p.J (q*p.seed+p.s*mixed q f.F) u=0 →
   umZ (rho^(2*depthE))∣resultant f.F (source q (q*p.seed) u) 1 p.s)
  (test:
   (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
    (∑ i: ↥(regularSites f),Fintype.card (ubo.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (q*p.seed+p.s*mixed q f.F))) +
    Fintype.card (ud2 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
    Fintype.card (uwS depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
    Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-f.WF) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
    Fintype.card (ud7 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ p.J+4*p.s ∧
   E.card≤2097152*mixed q f.F ∧
   (∀ j a,((Q.coeff j).coeff a).natDegree≤ q*p.seed+p.s*mixed q f.F) ∧
   ubm Q wY+2*p.b*(regular f).card ≤
    old+p.s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary p f i) (f.k i) p.s ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    IsCoprime rho (((ubu f.F z).coeff 1).eval P) →
    old<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:= ↥(regular f)
 let E:= ↥(exceptionalSites f)
 let reg:R→I:=Subtype.val
 let ex:E→I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=> uCB6 f le_rfl mid e.val e.property
 have cover (i:I) (hi:i∈regular f): ∃ r:R,reg r=i∧p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have mark (i:I) (n:missed p f i≠0):
   (∃ r:R,reg r=i∧p.b=missed p f i) ∨
    (∃ e:E,ex e=i∧missed p f (ex e)=missed p f i):=by
  rcases uCXZ p f i n with r | e
  ·obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp r
   rcases h12 with h1 | h2
   ·exact (n (by simp[missed,h1,hreg,hr])).elim
   ·have hm:missed p f i=p.b:=by simp[missed,h2,hreg]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
  ·exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have budget:(∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
   (∑ r:R,Fintype.card (ubo.Tests (primary p f r.val) p.s p.b p.J (q*p.seed+p.s*mixed q f.F))) +
   Fintype.card (ud2 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
   Fintype.card (uwS depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
   Fintype.card (ud7 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)):=by
  rw[uCB5 p hr f (q*p.seed) (mixed q f.F),f.fw]
  exact test
 have cap:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩:=uCPK
  (w:=wY) (W:=old+2*depthE*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed)
  (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
  (regular f) p.b f.k (primary p f) (missed p f) (fun _=> p.b) (fun e=> missed p f e.val)
  (fun e=> tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
  (ubx.ugF u₀ u₁ q) d red.1 red.2.1 cap
  (fun r=> (Finset.mem_filter.mp r.property).2.1) (fun r=> (Finset.mem_filter.mp r.property).2.2)
  L (fun e=> tailDegree f e.val)
  (fun e=> (show tailDegree f e.val≤4 by unfold tailDegree;split_ifs<;>decide).trans room)
  Ln (fun e=> by unfold tailPower;split_ifs<;>decide) Lb Lf rho pn away depthE old
  rfl jetFactor (fun e=> (Finset.mem_filter.mp e.property).2.2) budget
 have card:Fintype.card R≤2097152:=by
  rw[Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩
theorem uA3S {J:Type} [Fintype J] [DecidableEq J] (k m:J→ℕ) (Az:Finset J)
  (b extra A:ℕ) (hsub:(Finset.univ.filter fun i=> k i=3) ⊆ Az) (hbase:0<b*A) (agreement:A≤ Az.card):
  2*(b*A+(∑ i,m i)+extra*(Finset.univ.filter fun i=> k i=3).card)-1 <
  ∑ i,if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i:=by
 have hsplit (i:J):
   (if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i) =
   (if i∈Az then 2*b else 0)+2*m i +
    (if i∈(Finset.univ.filter fun i=> k i=3) then 2*extra else 0):=by
  by_cases hf:i∈Az
  ·have h3:(k i=3)↔i∈(Finset.univ.filter fun i=> k i=3):=by simp
   simp only[hf,ite_true,h3]
   split_ifs<;>ring
  ·have n3:i ∉ (Finset.univ.filter fun i=> k i=3):=fun h=> hf (hsub h)
   simp[hf,n3]
 simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 have hmul:=Nat.mul_le_mul_left b agreement
 rw[← Finset.mul_sum,Nat.mul_left_comm Az.card 2 b,Nat.mul_comm Az.card b,
  Nat.mul_left_comm (Finset.univ.filter fun i=> k i=3).card 2 extra,
  Nat.mul_comm (Finset.univ.filter fun i=> k i=3).card extra]
 omega
theorem uBQM (p:Plan) (hb:1≤ p.base*A6430) {J:Type} [Fintype J] (m:J→ℕ) (point:J→Fin 6)
  (cnt:Fin 6→ℕ) (e:Finset J)
  (hclass: ∀ i,classMiss p (point i)=m i)
  (hsum:(∑ i,classMiss p (point i)) = ∑ c,(Nat.cast (cnt c):ℕ)*classMiss p c)
  (h3:e.card=cnt 5):
  ((2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card)-1:ℕ):ℤ)=2*((p.base:ℤ)*A6430 +
   (∑ c,(cnt c:ℤ)*classMiss p c)+((p.b:ℤ)+p.boost)*cnt 5)-1:=by
 simp only[Nat.cast_id] at hsum
 have hmiss:(∑ i,m i) = ∑ c,cnt c*classMiss p c:=
  (Finset.sum_congr rfl (fun i _=> (hclass i).symm)).trans hsum
 have hpos:1≤2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left hb _) _))
 rw[Nat.cast_sub hpos,hmiss,h3]
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one]
private theorem uBiE {α:Type} [Fintype α] (k:α→ℕ) (p:α→Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=> k i=2∧¬ p i)).card≤(Finset.univ.filter fun i=> k i=2).card:=by
 exact Finset.card_le_card (fun i hi=> Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
private theorem uBiJ (cnt:Fin 6→ℕ) (n0 n1 n2 n3 e1 e2 reg:ℕ)
  (all:n0+n1+n2+n3=2097152) (fin:e1≤ n1) (regular:reg≤ n2)
  (ex:n2-reg=e2) (c0:cnt 0=n0) (c1:cnt 1=n1-e1)
  (c2:cnt 2=e1) (c3:cnt 3=reg) (c4:cnt 4=e2) (c5:cnt 5=n3):
  (fun c=> (cnt c:ℤ)) = ![(n0:ℤ),(n1:ℤ)-e1,(e1:ℤ),2097152-(n0:ℤ)-n1-n3-e2,(e2:ℤ),(n3:ℤ)]:=by
 funext c
 fin_cases c
 ·change (cnt 0:ℤ)=(n0:ℤ);omega
 ·change (cnt 1:ℤ)=(n1:ℤ)-e1;omega
 ·change (cnt 2:ℤ)=(e1:ℤ);omega
 ·change (cnt 3:ℤ)=2097152-(n0:ℤ)-n1-n3-e2;omega
 ·change (cnt 4:ℤ)=(e2:ℤ);omega
 ·change (cnt 5:ℤ)=(n3:ℤ);omega
theorem uAAQ {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap: ∀ i,f.k i≤3) (tau:ℕ):
  (fun c=> (classCount f c:ℤ))=(nativeProfile d tau).counts:=by
 obtain ⟨a₀,a₁,a₂,a₃⟩:=ueQ d cap
 obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩:=uASf f cap
 have cOne:=c₁.trans (uqb.uDG9 f)
 have fin:(uld.finiteOnes f).card=(uui d.D).card:=by
  have b:uld.finiteOnes f =
    (Finset.univ.filter fun i=> f.k i=1∧ueK.exceptional f i):=by
   simp only[uld.finiteOnes,ite_true]
  exact congrArg Finset.card (b.trans (uAVg d).1.symm)
 have exc:=ucu.uss d
 have regLe:(regular f).card≤ count f.k 2:=by
  exact uBiE f.k (ueK.exceptional f)
 exact uBiJ (classCount f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (uui d.D).card
  (ucu.nativeExceptional d.D) (regular f).card d.D.n_sum_eq_N (u0L d.D)
  (regLe.trans (le_of_eq a₂.symm)) ((congrArg (fun n:ℕ=> n-(regular f).card) a₂).trans exc)
  (c₀.trans a₀.symm) (cOne.trans (congrArg₂ Nat.sub a₁.symm fin)) (c₂.trans fin) c₃
  (c₄.trans exc) (c₅.trans a₃.symm)
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZ45ExteriorCommon49

section UnitZTilt64
namespace ProximityPrize.SubmissionBinaryLower.u9Q
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
/-- Increasing the primary requirement at the sites of orders zero and one
allows us to use the lower bound on the gap when checking the spatial load. -/
theorem uCTP {u₀ u₁:I→K} {q:ℕ} (p:Plan) (boost:p.boost=0)
  {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (agreement:A6430≤Az.card) (g W:ℕ)
  (low:(p.tilt:ℤ)*g≤(p.tilt:ℤ)*G_val f.WF f.k Az)
  (width:(W:ℤ)=2*(((p.base:ℤ)+3*p.tilt)*A6430+(∑ i,(missed p f i:ℤ))+
    ((p.b:ℤ)+2*p.tilt)*(three f).card+(p.tilt:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:=by
 have charge:=uld.uz9 d cap
 rw[charge] at low
 let k:ℤ:=p.tilt
 let a:ℤ:=(p.base:ℤ)+3*k
 let b:ℤ:=(p.b:ℤ)+2*k
 have split (i:I):
    ((if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(missed p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  · have ht:i∈three f↔f.k i=3:=by simp[three]
    have hi:=cap i
    simp only [ht]
    unfold uoj.primary a b k
    interval_cases v:f.k i<;>norm_num[h,boost]<;>ring
  have neg:i∉three f:=fun e=>h (uld.upI d e)
  simp[h,neg]
 have eq:((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(∑ i,(missed p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+ (three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
 have agree:((A6430:ℤ)*a)≤(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast agreement) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ) by exact_mod_cast h
 rw[eq,width]
 dsimp only [a,b,k] at agree ⊢
 linarith only [low,agree]
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZTilt64
end
section
section UnitGroupOfZ45BigExteriorMoments6430
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Interior moment bounds, `64.65` P64 Allowance Receipt, and Moment Receipts -/
def uus:Fin 8→ℕ:= ![15276773,68543062665,1981897603,71872524506972168,389227312231912210812,16278809304658880280,15524700375681,2261841616405]
private theorem uAPq:
  affineMoments 1048575 2282 6692 2283 = ![2607186,3966398968,0,4159064814671116,7119279196513282813,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPr:
  affineMoments 1048575 2282 6692 6693 = ![12673011,49136789758,0,51523595854704946,236773472386281080908,0,0,0]:=by
 apply udB 1048575 2282 6692 2283 2205 0 2282 0 2283 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uDbV:
  affineMoments 1048575 2282 6692 8975=uus:=by
 apply udB 1048575 2282 6692 6693 1141 1 2281 2 2281 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def uuG:Fin 8→ℕ:= ![15260954,68433934381,1979293841,71758095342252870,388387912454378009990,16248083187789274024,15495397633569,2257880424961]
private theorem uAEA:
  affineMoments 1048575 2281 6688 2282 = ![2604903,3961189162,0,4153601944949569,7106812927808712559,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEB:
  affineMoments 1048575 2281 6688 6688 = ![12657192,49040680284,0,51422817886077636,236137493639688770974,0,0,0]:=by
 apply udB 1048575 2281 6688 2282 2203 0 2281 0 2282 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEC:
  affineMoments 1048575 2281 6688 6689 = ![12659473,49055935612,0,51438814239034896,236244477248266925854,0,0,0]:=by
 rw[show (6689:ℕ)=6688+1 by decide,momentsNext,uAEB]
 decide +kernel
private theorem uAED:
  affineMoments 1048575 2281 6688 8969 = ![15260953,68433925412,1979291560,71758085937585976,388387828103920637704,16248061735744088810,15495377175280,2257875222000]:=by
 apply udB 1048575 2281 6688 6689 1140 1 2281 2 2279 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uBeI:
  affineMoments 1048575 2281 6688 8970=uuG:=by
 rw[show (8970:ℕ)=8969+1 by decide,momentsNext,uAED]
 decide +kernel
theorem uCCL (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤421126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)≤20971520+690*v ∧ 12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))≤8388608+160*v ∧ 3*t≤3*n₀+4*(n₁+(8*t+12*n₀+7*n₁-2097176))+4 ∧ 70*n₁+32*(2*E+16*v)+70*B≤35*((8*t+12*n₀+7*n₁-2097176)+1024))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -2831501774605923764807+10453190723243651*t+20050250121865024*n₀+10018094655277602*n₁-10968850840941958*v+403231004327084*E-1783473235687199*z+1781472436384312*r ∧
  0 < -2831985402340973609399+10453190158588353*t+20050416419844358*n₀+10018261495167742*n₁-10968299169084040*v+403237590411740*E-1783546469559316*z+1779932653716896*r ∧
  0 < -2832201911300800610996+10453116924716236*t+20050583664685142*n₀+10018428740008526*n₁-10968299169084040*v+403377282243040*E-1783399905475888*z+1779712807676188*r ∧
  0 < -5663003545078425889830+20906381431226348*t+40100500214458254*n₀+20036189295929648*n₁-21937701665870006*v+806462008065580*E-3566946468770636*z+3562944870167144*r ∧
  0 < -5663970800548525579014+20906380301915752*t+40100832810416922*n₀+20036522975709928*n₁-21936598322154170*v+806475180234892*E-3567092936514870*z+3559865304832312*r ∧
  0 < -5664403818468179582208+20906233834171518*t+40101167300098490*n₀+20036857465391496*n₁-21936598322154170*v+806754563897492*E-3566799808348014*z+3559425612750896*r:=by
 rcases band with ⟨room,space,location,hits⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev uc0:Plan:=⟨3042,2282,868,6692,0,684967612,0,0,143,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,843,11195471190,96,142,428263,8649555703,(if q=1 then 19842929741 else 35362162237),0,0⟩
def uiF (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem uA3W:
  rankKerD 2173 2281=7100325306∧localMoment 2173 2281=16738754721234:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3X:
  rankKerD 2174 2281=7107648425∧localMoment 2174 2281=16760325956875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3Y:
  rankKerD 2174 2282=7110012650∧localMoment 2174 2282=16769146092275:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3Z:
  rankKerD 2315 2281=8185277855∧localMoment 2315 2281=20003430001585:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3a:
  rankKerD 2317 2282=8203899025∧localMoment 2317 2282=20062661560501:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3j:
  rankKerD 3039 2281=15146401381∧localMoment 3039 2281=43824389855309:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3k:
  rankKerD 3040 2281=15157670280∧localMoment 3040 2281=43866548007210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uA3l:
  rankKerD 3042 2282=15185139350∧localMoment 3042 2282=43971699114426:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2364225,7107648425,-8820135400),
  (9687344,7100325306,-30391371041),
  (9687344,7100325306,-30391371041),
  (27469070,15157670280,-105151107216),
  (18621170,8185277855,-59231558916),
  (38737969,15146401381,-147309259117)] c
def ukY:Fin 6→ℤ:= ![0,0,0,3261944,0,0]
def ukw:Fin 6→ℤ:= ![0,0,0,0,346775,0]
def ukx:Fin 6→ℤ:= ![0,0,0,0,3262955839,0]
def umj:ℕ:=16748739
theorem uAEy:
  (∑ i:Fin 1141,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1141,(a+2*i.val+1))=1141*(a+1)+2*(1141*1140/2):=by
  have eq (i:Fin 1141):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1141,if h:i<1141 then (⟨i,h⟩:Fin 1141).val else 0) =
    ∑ i∈Finset.range 1141,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uDhn:
  (∑ i∈Finset.range 143,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=346775:=by
 have h:=uxM 143 2283 2 0
 have eq:(∑ i∈Finset.range 143,(((((2282:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 143,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 143,((2283:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uDho:
  (∑ i∈Finset.range 143,
   (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6692+2282:ℕ):ℤ)+5*i+1)))) =
   3262955839:=by
 have h:=uxM 143 20489925 31648 12
 have eq:(∑ i∈Finset.range 143,
   (((((2282:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6692+2282:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 143,((20489925:ℤ)+(31648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 143,((20489925:ℤ)+(31648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def uie (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1) +
  ukw c*(T+1)+ukx c*H)
theorem uAEc (q H:ℕ) (n:Fin 6→ℕ):
  uxv uc0 q H n=uie q H (fun c=> n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3W.1,uA3W.2,
    uA3X.1,uA3X.2,
    uA3Y.1,uA3Y.2,
    uA3Z.1,uA3Z.2,
    uA3a.1,uA3a.2,
    uA3j.1,uA3j.2,
    uA3k.1,uA3k.2,
    uA3l.1,uA3l.2] <;>
   ring
 have hr:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,ukY]
  ·simp[regularDebt,ukY,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,ukY]
  ·change (Fintype.card (ubo.Tests 3042 2282 868 6692
    (q*684967612+2282*H)):ℤ)=3261944*((q:ℤ)*684967612+2282*H+1)
   rw[ubo.card_tests 3042 2282 868 6692 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,ukY]
  ·simp[regularDebt,ukY]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx,usa]
  ·simp[unv,ukw,ukx]
  ·change usa 2282 (6692+2282) (q*684967612) H 143 1 =
    346775*((q:ℤ)*684967612+1)+3262955839*H
   rw[u81,uDhn,uDho]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (wf:ℤ) (n:Fin 6→ℤ):ℤ:=
 2*(2174*(A6430:ℤ)+(∑ c,n c*classMiss uc0 c)+868*n 5+
  0*(0+1048574-wf))-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.wf a.counts
 let T:ℤ:=q*uc0.seed
 momentFormula uus W T q h a.tau 1 -
  momentFormula uuG (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 2282*(umU uus T q h -
     umU uuG (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.wf a.counts+2282*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s≤ W ∧
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0 (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5664000)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤522962)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<331268001+1053*a.n3)
  (band:110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)≤20971520+690*a.n3 ∧ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))≤8388608+160*a.n3 ∧ 3*(a.wf-5242874)≤3*a.n0+4*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))+4 ∧ 70*a.n1+32*(2*a.e2+16*a.n3)+70*B≤35*((8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)+1024))
  (hEv:a.e2+3*a.n3≤275571):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:unW a.wf a.counts =
   10062564911-1736*(a.n0+a.n1)-1450*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold unW Profile.counts classMiss uc0 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((6692:ℤ)+2282)+a.tau*2282≤_
  rcases band with ⟨room,space,location,hits⟩<;>linarith
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((6692:ℤ)+2282-5)+a.tau*(2282-1)≤_
  rcases band with ⟨room,space,location,hits⟩<;>linarith
 ·have all:=uCCL t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -2831501774605923764807+10453190723243651*t+20050250121865024*a.n0+10018094655277602*a.n1-10968850840941958*a.n3+403231004327084*a.e2-1783473235687199*a.tau+1781472436384312*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -2831985402340973609399+10453190158588353*t+20050416419844358*a.n0+10018261495167742*a.n1-10968299169084040*a.n3+403237590411740*a.e2-1783546469559316*a.tau+1779932653716896*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -2832201911300800610996+10453116924716236*t+20050583664685142*a.n0+10018428740008526*a.n1-10968299169084040*a.n3+403377282243040*a.e2-1783399905475888*a.tau+1779712807676188*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -5663003545078425889830+20906381431226348*t+40100500214458254*a.n0+20036189295929648*a.n1-21937701665870006*a.n3+806462008065580*a.e2-3566946468770636*a.tau+3562944870167144*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -5663970800548525579014+20906380301915752*t+40100832810416922*a.n0+20036522975709928*a.n1-21936598322154170*a.n3+806475180234892*a.e2-3567092936514870*a.tau+3559865304832312*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -5664403818468179582208+20906233834171518*t+40101167300098490*a.n0+20036857465391496*a.n1-21936598322154170*a.n3+806754563897492*a.e2-3566799808348014*a.tau+3559425612750896*r :=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,uus,uuG,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.uACz
end
section
namespace ProximityPrize.SubmissionBinaryLower.uACz
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(2174*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  868*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat

private theorem uAmI {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF≤5664000):
 (ulZ f:ℤ)=
  2*(2174*(A6430:ℤ)+(∑ i,(missed uc0 f i:ℤ))+
  868*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold ulZ
 apply Int.toNat_of_nonneg
 have h:0≤∑ i,(missed uc0 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _)
 unfold A6430
 omega
def u3c {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+2282*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.Tests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=> missed uc0 f e.val)) +
  Fintype.card (uwS 1141 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=> missed uc0 f e.val) (fun e=> tailDegree f e.val))
def u3b {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*1141*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree≤ uc0.J →
  u0J f.F rho 1141 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 →
  umZ (rho^(2*1141))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=uABE uus q H h (unW a.wf a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=uABE uuG q H h (unW a.wf a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
   (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
   h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (hi:f.WF≤5664000):
  (ulZ f:ℤ)=unW (f.WF:ℤ) (fun c=> classCount f c):=by
 have hm:(∑ i,(missed uc0 f i:ℤ))=∑ c,(classCount f c:ℤ)*classMiss uc0 c:=by
  rw[←sum_class f (fun c=>(classMiss uc0 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (uAAB uc0 f i (cap i)).2.1.symm
 rw[uAmI f hi,hm,unW,(uASf f cap).2.2.2.2.2]
 rfl
theorem uAPv {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF≤5664000) (pass:uxV (nativeProfile native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2282*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=unW a.wf a.counts+2282*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← uAAQ native cap tau,uAQE f cap hi]
  simp only[a,nativeProfile,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=uAE1 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula uus W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2282 q (q*684967612) 6692 tau h 1 =
   momentFormula uus W ((q:ℤ)*684967612) q h tau 1
  have ht:((q*684967612:ℕ):ℤ)=(q:ℤ)*684967612:=by push_cast;rfl
  rw[← ht]
  exact (ufm 1048575 W 2282 q (q*684967612) 6692 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*684967612:ℕ) q h tau 1) uDbV)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2281 q (q*684967612-H) 6688 tau h 2 =
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*684967612-H) q h tau 2
  have ht:((q*684967612-H:ℕ):ℤ)=(q:ℤ)*684967612-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (ufm 1048575 (W-f.WF) 2281 q (q*684967612-H) 6688 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*684967612-H:ℕ) q h tau 2) uBeI)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤11000:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=uAin p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)≤ uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 1141 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[uAeG,uAEy]
  push_cast;rfl
 have hwfEq:momentFormula uus W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula uus W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula uuG ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2282*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+2282*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤15820 ∧
  E.card≤2097152*(42*q)+1000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤685063456*q) ∧
  ubm Q wY≤16793281311 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2174:ℤ)*((Az z).card-(A6430:ℤ))≤220308999)
private theorem uBUq (wf n0 n1 v E B:ℤ) (hn0:0≤n0) (hn1:0≤n1) (hv:0≤v) (hE:0≤E) (hB:0≤B)
  (hZ:2097176+16*v+E+4*B≤8*(wf-5242874)+12*n0+7*n1)
  (hband:110*n0+175*n1+85*(8*(wf-5242874)+12*n0+7*n1-2097176)≤20971520+690*v ∧ 12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))≤8388608+160*v ∧ 3*(wf-5242874)≤3*n0+4*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))+4 ∧ 70*n1+32*(2*E+16*v)+70*B≤35*((8*(wf-5242874)+12*n0+7*n1-2097176)+1024)):
  wf≤5557450∧v≤26215∧E≤128000:=by
 rcases hband with ⟨room,space,location,hits⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem uCDJ (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1736*reg ≤
    2*(2174*(A6430:ℤ)+868*reg+143*ex2+868*ex3)-1+2282*(wf-1048574)+0)
  (hord:(2*2174)*c+2*868*ex3+2282*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤80500) (he:ex2≤128000):
  w-lineSum+2*2174*(c-(A6430:ℤ))≤220308999:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem uAGW (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=868*r+143*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem uAEz {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5664000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤522962)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card≤275571)
  (vCap:(three f).card≤91857)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (floor:∀ t∈S,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<80501)
  {z:K} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map ucP.ι).eval x=0∧((d.D.gj 0).map ucP.ι).eval x=0) →
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+690*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ 70*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ))+70*(outside.card:ℤ)≤35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤1000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤522962:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤275571:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (nativeProfile d den.natDegree) rho.natDegree:=by
  apply uAE0 (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast u0L d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤522962:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=uAPv hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F≤ q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ uc0.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 1141
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1141=2282 by decide];exact hsurp)
 have qd':Q.natDegree≤15820:=qd.trans (by decide:uc0.J+4*uc0.s≤15820)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤685063456*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F≤685063456*q:=by
   change q*684967612+2282*mixed q f.F≤685063456*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[← same,urY]
  exact (ucu.uss d).symm
 have hms:(∑ i,missed uc0 f i)=868*(regular f).card+143*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f kcap)
 have hbase3000:uc0.base=2174:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)≤5557450∧((three f).card:ℤ)≤26215∧((ex2 f).card:ℤ)≤128000:=by
  have hb:=uBUq d.D.W_F d.D.n0 d.D.n1 d.D.n3 (ucu.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=ucu.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,←c3];exact hb
 have hwtZ:(ubm Q wY:ℤ)+1736*((regular f).card:ℤ) ≤
    2*(2174*(A6430:ℤ)+868*((regular f).card:ℤ)+143*((ex2 f).card:ℤ)+
       868*((three f).card:ℤ))-1+2282*((f.WF:ℤ)-1048574)+0:=by
  have hfl:1048574≤f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[uAmI f wfHi,←Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have hWmax:ubm Q wY≤16793281311:=by
  unfold A6430 at hwtZ
  omega
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (uCTP uc0 rfl b kcap
     (agreement t ht) 0 (ulZ f) (floor t ht) (uAmI f wfHi))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2174:ℤ)*((Az t).card-(A6430:ℤ))≤220308999:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤80500:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=uAjL uc0 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have hE2le:((ex2 f).card:ℤ)≤128000:=htight.2.2
  change (2*(2174:ℤ))*((Az t).card:ℤ)+2*(868:ℤ)*((three f).card:ℤ) +
   (2282:ℤ)*_≤_ at hord
  exact uCDJ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem uAGi {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5664000)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤522962)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card≤275571)
  (vCap:(three f).card≤91857)
  (geom:ujF.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈U,G_val f.WF f.k (Az t)<80501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map ucP.ι).eval x=0∧((d.D.gj 0).map ucP.ι).eval x=0) →
   110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+690*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ 70*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ))+70*(outside.card:ℤ)≤35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  u3a u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=uAiq S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤421126:=by omega
 have cm:rho.natDegree*mixed q f.F≤421126*(42*q):=Nat.mul_le_mul dr height
 have reserve:421126*(42*q)≤1000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact uAio f den red mzero
   (ulZ f+2*1141*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1141
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>agreement t (sub ht)) floor gap d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) (fun t ht=>units t (sub ht)) jfac
end
end ProximityPrize.SubmissionBinaryLower.uACz
end
end UnitGroupOfZ45BigExteriorMoments6430

section UnitGateShort41
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZE
private theorem uow:
  affineMoments 1048575 3665 23969 3666 =
   ![6721611,16423136210,0,17220881839832645,47340204177699941105,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  affineMoments 1048575 3665 23969 23968 =
   ![81138592,1044605359272,0,1095346920036553320,17623473271695349270860,0,0,0]:=by
 apply udB 1048575 3665 23969 3666 10151 0 3665 0 3666 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  affineMoments 1048575 3665 23969 23969 =
   ![81142257,1044693201992,0,1095439029709963040,17625680956347633439820,0,0,0]:=by
 rw[show (23969:ℕ)=23968+1 by decide,momentsNext,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 3665 23969 =
   (81142257,1044693201992,1095439029709963040,17625680956347633439820):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 3664 23964 3665 =
   ![6717945,16409700320,0,17206793308193840,47288569709243720780,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  affineMoments 1048575 3664 23964 23963 =
   ![81099966,1043885752478,0,1094592358450499186,17607644079902323371608,0,0,0]:=by
 apply udB 1048575 3664 23964 3665 10149 0 3664 0 3665 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  affineMoments 1048575 3664 23964 23964 =
   ![81103630,1043973552910,0,1094684423781772970,17609850241435637057600,0,0,0]:=by
 rw[show (23964:ℕ)=23963+1 by decide,momentsNext,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 3664 23964 =
   (81103630,1043973552910,1094684423781772970,17609850241435637057600):=by
 rw[uj1,uou];rfl
private theorem uuX:
  rankKerD 8110 3665=194839675965∧localMoment 8110 3665=1311048520903500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  rankKerD 8110 3664=194796904625∧localMoment 8110 3664=1310684685229210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  rankKerD 8109 3664=194744180715∧localMoment 8109 3664=1310202694232220:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  rankKerD 8483 3665=215021721991∧localMoment 8483 3665=1499301046644263:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  rankKerD 8481 3664=214863220209∧localMoment 8481 3664=1497831279017700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  rankKerD 8108 3664=194691464134∧localMoment 8108 3664=1309720822096952:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  rankKerD 10136 3665=316736870236∧localMoment 10136 3665=2552312015218180:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  rankKerD 10133 3664=316461860359∧localMoment 10133 3664=2549351278744652:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 16220*A6430+746*(regular f).card+0*236640+4052*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 8110
 else if f.k i=1 then 8110
 else if f.k i=2 then (if i∈regular f then 8483 else 8110)
 else 10136
noncomputable def ufg {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 373 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 3665:ℤ)*(T+1)-q*localMoment m 3665 -
  ((rankKerD (m-k) 3664:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3664)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8110 0 +
 (n₁:ℤ)*uc6 q T H 8110 1 +
 (nₑ:ℤ)*uc6 q T H 8110 2 +
 (nᵣ:ℤ)*uc6 q T H 8483 2 +
 (n₃:ℤ)*uc6 q T H 10136 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=463616365*q
 ((W+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
  (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
  (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8483 3665 373 23968:ℤ)*((T:ℤ)+3665*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -11899715040489518688866+37599926236455670*t+97766199527662038*n₀+48879828398633898*n₁ -45007036661871770*n₃+252720575142*nₑ
  else
   -11899284933622061473778+37599922830103210*t+97766611702087134*n₀+48880245001867434*n₁ -45003041803560410*n₃+673752001482*nₑ
 else
  if upper=false then
   -23799430055315856287228+75199852391807710*t+195532398844443094*n₀+97759656691834634*n₁ -90014073226664052*n₃+505441150284*nₑ
  else
   -23798569841580941857052+75199845579102790*t+195533223193293286*n₀+97760489898301706*n₁ -90006083510041332*n₃+1347504002964*nₑ
theorem unk (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (16220*A6430-1+746*(nᵣ:ℤ)+0*(236640-t)+4052*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ ∧
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤91857) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1300*(2*n₀+n₁)≤316483000+1197*n₃:=by
 have result:1000*t+1300*(2*n₀+n₁)≤316483000+1197*n₃:=by
  unfold ulO at hfail
  push Not at hfail
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤38628 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤463770295*q) ∧
  ubm Q wY≤41244356453 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8110:ℤ)*((Az z).card-(A6430:ℤ))≤326185000)
private theorem un8 (W q T:ℕ) (h:1048575*23968≤ W) (r:q*23968≤ T+1):
  (linearDimension 1048575 W 3665 q T 23968 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*81142257-q*1044693201992) -
    (((T:ℤ)+1)*1095439029709963040-q*17625680956347633439820):=by
 have ss:=ulF 1048575 W 3665 q T 23968 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*23963≤ W-WF) (r:q*23963≤ T-H+1):
  (linearDimension 1048575 (W-WF) 3664 q (T-H) 23963 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*81103630-q*1043973552910) -
    (((T:ℤ)-H+1)*1094684423781772970-q*17609850241435637057600):=by
 have cs:=ulF 1048575 (W-WF) 3664 q (T-H) 23963 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 8110 0 else 0) +
   (if i∈s1 then uc6 q T H 8110 1 else 0) +
   (if i∈s2e then uc6 q T H 8110 2 else 0) +
   (if i∈s2r then uc6 q T H 8483 2 else 0) +
   (if i∈s3 then uc6 q T H 10136 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5664000)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (746:ℤ) else 0) +
    (if i∈three f then (4052:ℤ) else 0) +
    (if i∈Az then (16220:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   746*((regular f).card:ℤ)+4052*((three f).card:ℤ)+16220*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   16220*A6430-1+746*((regular f).card:ℤ) +
    0*(236640-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1476980:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476980:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5664000)
  (hnr:2097152-243900-275570≤ nr):
  let W:=16220*1476980+746*nr+0*236640+4052*n₃-0*(wf-5242874)-1
  1048575*23968≤ W∧1048575*23963≤ W-wf∧wf≤ W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5664000)
  (hn₃:n₃≤91857)
  (hwt:Wq+746*nr ≤
   (16220*1476980+746*nr+0*236640+4052*n₃-0*(wf-5242874)-1) +
    3665*(wf-1048574)):
  Wq≤41244356453:=by
 omega
theorem usB {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5664000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤243900+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤275570)
  (vCap:(three f).card≤91857)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤89000):
  uj2 u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤316483000+1197*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=463616365*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    16220*A6430-1+746*((regular f).card:ℤ) +
    0*(236640-((f.WF-5242874:ℕ):ℤ))+4052*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,← hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤275570:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-243900-275570≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*23968≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23963≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 3665 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 3664 q (T-H)):=by
   have hd:ucC f i≤10136:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(3665+2*ucC f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3664+2*(ucC f i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 3665 q T hr1
   have b:=udb (ucC f i-f.k i) 3664 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 3665 q T 23968 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 3664 q (T-H) 23963 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8483:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3665 373 23968 (T+3665*H))) =
     (regular f).card*(feeRows 8483 3665 373 23968*(T+3665*H+1)):=by
   exact uvr 8483 3665 373 23968 (T+3665*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (ucC f i) 3665 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3665 373 23968 (T+3665*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3664 q (T-H) 23963) <
    Fintype.card (TotalSlots wY W 3665 q T 23968) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 3664 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 3664 q (T-H) 23963 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8483 3665 373 23968:ℤ)*((T:ℤ)+3665*H+1)) <
     (linearDimension wY W 3665 q T 23968 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3664 q (T-H) 23963 2:ℤ)+_ <
     (linearDimension 1048575 W 3665 q T 23968 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8483 3665 373 23968*(T+3665*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8483 3665 373 23968:ℤ)*((T:ℤ)+3665*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3665) (q:=q) (T:=T) (H:=H) (J:=23968)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R→I) (fun _=> 373) (regular f) 373
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤463770295*q:=by
   intro j a
   have:T+3665*H≤463770295*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY≤41244356453:=by
   have h1:ubm Q wY+746*(regular f).card ≤
     W+3665*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8110:ℤ)*((Az z).card-(A6430:ℤ))≤326185000:=by
   intro z hz
   have hsite (i:I):
     (16220:ℤ)+3665*ucU.charge (f.k i) +
      (if i∈three f then (4052:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+746*((regular f).card:ℤ) ≤
     (16220*A6430-1+746*((regular f).card:ℤ) +
      0*(236640-((f.WF-5242874:ℕ):ℤ))+4052*((three f).card:ℤ)) +
     3665*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(326185000:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end uAZE
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitGateShort41
end
