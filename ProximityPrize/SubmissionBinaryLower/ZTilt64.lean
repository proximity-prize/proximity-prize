import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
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
def Profile.counts (a:Profile):Fin 6->ℤ:=
 ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]
noncomputable def nativeProfile {u₀ u₁:BinaryIRSProfile.Index-> BinaryIRSProfile.Field} {q:ℕ} {f:Model u₀ u₁ q}
  {z:BinaryIRSProfile.Field} {P:BinaryIRSProfile.Field[X]} {Az:Finset BinaryIRSProfile.Index}(d:NativeAt f z P Az)(tau:ℕ):Profile:=
 ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,ucu.nativeExceptional d.D,(uui d.D).card⟩
def momentFormula (M:Fin 8->ℕ)(W T q h tau a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  tau*((T+1)*M 2-q*M 6-h*M 7)
def umU (M:Fin 8->ℕ)(T q h:ℤ):ℤ:=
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
lemma uABE (M:Fin 8->ℕ)(q H h W T tau a k:ℤ):
  37*q*momentFormula M W (T-k*H) q h tau a =
   (42*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a +
   (H-5*q-h)*momentFormula M W (T-k*(42*q)) q 0 tau a +
   h*momentFormula M W (T-k*(42*q)) q (37*q) tau a:=by
 unfold momentFormula;ring
private lemma uCB6 {u₀ u₁:I->K} {q H:ℕ}(f:Model u₀ u₁ q)(height:mixed q f.F<= H)(a:(f.F.coeff 1).coeff 2=0)(i:I)(b:i∈exceptionalSites f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 (tailDegree f i) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^(tailPower f i)*L:=by
 obtain ⟨ord,ex⟩:=(Finset.mem_filter.mp b).2;rcases ord with one | two
 .obtain ⟨L,n,cap,eq⟩:=ukE f height i ex
  have h1:5-(2*f.k i-1)=tailDegree f i:=by simp[tailDegree,one]
  have h2:2*f.k i-1=tailPower f i:=by simp[tailPower,one]
  rw[h1] at cap;rw[h2] at eq;exact ⟨L,n,cap,eq⟩
 .obtain ⟨L,n,cap,eq⟩:=uCBW f height a i two ex
  have h1:1=tailDegree f i:=by unfold tailDegree;rw[ite_eq_right (fun h=> by omega)]
  have h2:4=tailPower f i:=by unfold tailPower;rw[ite_eq_right (fun h=> by omega)]
  rw[h1] at cap;rw[h2] at eq;exact ⟨L,n,cap,eq⟩
private lemma uCB5 {u₀ u₁:I->K} {q:ℕ}(p:Plan)(d:p.r=0)(f:Model u₀ u₁ q)(T H:ℕ):
  (∑ r: ↥(regular f),Fintype.card (ubo.TightTests (primary p f r.val) p.s p.b p.J q (T+p.s*H))) =
   (∑ i: ↥(regularSites f),Fintype.card (ubo.TightTests (primaryTest p f i.val) p.s (missed p f i.val) p.J q (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=> Fintype.card (ubo.TightTests (primary p f i) p.s p.b p.J q (T+p.s*H)))]
 rw[Finset.sum_coe_sort (regularSites f) (fun i:I=> Fintype.card (ubo.TightTests (primaryTest p f i) p.s (missed p f i) p.J q (T+p.s*H)))]
 have a:regular f ⊆ regularSites f:=fun i hi=> by
  obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
 calc
  _ = ∑ i∈regular f,Fintype.card (ubo.TightTests (primaryTest p f i) p.s (missed p f i) p.J q (T+p.s*H)):=by
   apply Finset.sum_congr rfl
   intro i hi
   obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
   simp[primaryTest,missed,hk,hreg]
  _=_:=by
   apply Finset.sum_subset a
   intro i hi hnot
   obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp hi
   rcases h12 with h1 | h2
   .have c:missed p f i=0:=by simp[missed,h1,hreg,d]
    rw[c];simp[ubo.TightTests,ubo.Slice]
   .exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim
lemma uAiX {u₀ u₁:I->K} {q:ℕ}(p:Plan)(m:p.r=0)(hs:1<= p.s)(aa:4<= p.J+p.s)(h g:ℕ)(f:Model u₀ u₁ q)(ab:(f.F.coeff 1).coeff 2=0)(d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)(hH:mixed q f.F<= q*p.seed)(wf:wY-1<= f.WF)(c:K[X])(pn:c≠0)(x: ∀ i:I,c.eval (BinaryIRSProfile.domain i)≠0)(o: ∀ u:Global K wY (h+2*g*c.natDegree) p.s q (q*p.seed),
   (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree<= p.J ->
   u0J f.F c g p.J (q*p.seed+p.s*mixed q f.F) u=0 ->
   umZ (c^(2*g))∣resultant f.F (source q (q*p.seed) u) 1 p.s)(test:
   (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
    (∑ i: ↥(regularSites f),Fintype.card (ubo.TightTests (primaryTest p f i.val) p.s (missed p f i.val) p.J q (q*p.seed+p.s*mixed q f.F))) +
    Fintype.card (ud2 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
    Fintype.card (uwS g p.J p.s (q*p.seed+p.s*mixed q f.F) c.natDegree) +
    Fintype.card (GradedSlots wY (h+2*g*c.natDegree-f.WF) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (h+2*g*c.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
    Fintype.card (ud7 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val))):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<= p.J+4*p.s /\
   E.card<=2097152*mixed q f.F /\
   (∀ j a,((Q.coeff j).coeff a).natDegree<= q*p.seed+p.s*mixed q f.F) /\
   ubm Q wY+2*p.b*(regular f).card <=
    h+p.s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (primary p f i) (f.k i) p.s <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) /\
   ∀ z ∉ E,∀ (P:K[X])(fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    IsCoprime c (((ubu f.F z).coeff 1).eval P) ->
    h<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:=↥(regular f);let E:=↥(exceptionalSites f);let reg:R->I:=Subtype.val;let ex:E->I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=> uCB6 f le_rfl ab e.val e.property
 have v (i:I) (hi:i∈regular f): ∃ r:R,reg r=i/\p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have y (i:I) (n:missed p f i≠0):
   (∃ r:R,reg r=i/\p.b=missed p f i) \/
    (∃ e:E,ex e=i/\missed p f (ex e)=missed p f i):=by
  rcases uCXZ p f i n with r | e
  .obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp r
   rcases h12 with h1 | h2
   .exact (n (by simp[missed,h1,hreg,m])).elim
   .have hm:missed p f i=p.b:=by simp[missed,h2,hreg]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
  .exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have t:(∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
   (∑ r:R,Fintype.card (ubo.TightTests (primary p f r.val) p.s p.b p.J q (q*p.seed+p.s*mixed q f.F))) +
   Fintype.card (ud2 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
   Fintype.card (uwS g p.J p.s (q*p.seed+p.s*mixed q f.F) c.natDegree) +
   Fintype.card (GradedSlots wY (h+2*g*c.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (h+2*g*c.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
   Fintype.card (ud7 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)):=by
  rw[uCB5 p m f (q*p.seed) (mixed q f.F),f.fw];exact test
 have cap:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d l).1
 obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩:=uCPK
  (w:=wY) (W:=h+2*g*c.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed)
  (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
  (regular f) p.b f.k (primary p f) (missed p f) (fun _=> p.b) (fun e=> missed p f e.val)
  (fun e=> tailPower f e.val) v y f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
  (ubx.ugF u₀ u₁ q) d l.1 l.2.1 cap
  (fun r=> (Finset.mem_filter.mp r.property).2.1) (fun r=> (Finset.mem_filter.mp r.property).2.2)
  L (fun e=> tailDegree f e.val)
  (fun e=> (show tailDegree f e.val<=4 by unfold tailDegree;split_ifs<;>decide).trans aa)
  Ln (fun e=> by unfold tailPower;split_ifs<;>decide) Lb Lf c pn x g h
  rfl o (fun e=> (Finset.mem_filter.mp e.property).2.2) t
 have card:Fintype.card R<=2097152:=by
  rw[Fintype.card_coe];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩
lemma uA3S {J:Type} [Fintype J] [DecidableEq J](k m:J->ℕ)(Az:Finset J)(b extra A:ℕ)(e:(Finset.univ.filter fun i=> k i=3) ⊆ Az)(f:0<b*A)(c:A<= Az.card):
  2*(b*A+(∑ i,m i)+extra*(Finset.univ.filter fun i=> k i=3).card)-1 <
  ∑ i,if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i:=by
 have d (i:J):
   (if i∈Az then 2*(b+m i+(if k i=3 then extra else 0)) else 2*m i) =
   (if i∈Az then 2*b else 0)+2*m i +
    (if i∈(Finset.univ.filter fun i=> k i=3) then 2*extra else 0):=by
  by_cases a:i∈Az
  .have h3:(k i=3)↔i∈(Finset.univ.filter fun i=> k i=3):=by simp
   simp only[a,ite_true,h3];split_ifs<;>ring
  .have n3:i ∉ (Finset.univ.filter fun i=> k i=3):=fun h=> a (e h)
   simp[a,n3]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 have g:=Nat.mul_le_mul_left b c
 rw[<- Finset.mul_sum,Nat.mul_left_comm Az.card 2 b,Nat.mul_comm Az.card b,
  Nat.mul_left_comm (Finset.univ.filter fun i=> k i=3).card 2 extra,
  Nat.mul_comm (Finset.univ.filter fun i=> k i=3).card extra]
 omega
lemma uBQM (p:Plan)(k:1<= p.base*A6430) {J:Type} [Fintype J](m:J->ℕ)(d:J->Fin 6)(a:Fin 6->ℕ)(e:Finset J)(g: ∀ i,classMiss p (d i)=m i)(f:(∑ i,classMiss p (d i)) = ∑ c,(Nat.cast (a c):ℕ)*classMiss p c)(h3:e.card=a 5):
  ((2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card)-1:ℕ):ℤ)=2*((p.base:ℤ)*A6430 +
   (∑ c,(a c:ℤ)*classMiss p c)+((p.b:ℤ)+p.boost)*a 5)-1:=by
 simp only[Nat.cast_id] at f
 have h:(∑ i,m i) = ∑ c,a c*classMiss p c:=
  (Finset.sum_congr rfl (fun i _=> (g i).symm)).trans f
 have j:1<=2*(p.base*A6430+(∑ i,m i) +
   (p.b+p.boost)*e.card):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left k _) _))
 rw[Nat.cast_sub j,h,h3];simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one]
private lemma uBiE {α:Type} [Fintype α](k:α->ℕ)(p:α->Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=> k i=2/\¬ p i)).card<=(Finset.univ.filter fun i=> k i=2).card:=by
 exact Finset.card_le_card (fun i hi=> Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
private lemma uBiJ (a:Fin 6->ℕ)(n0 n1 f n3 b d e:ℕ)(h:n0+n1+f+n3=2097152)(i:b<= n1)(g:e<= f)(ex:f-e=d)(j:a 0=n0)(k:a 1=n1-b)(l:a 2=b)(m:a 3=e)(n:a 4=d)(o:a 5=n3):
  (fun c=> (a c:ℤ)) = ![(n0:ℤ),(n1:ℤ)-b,(b:ℤ),2097152-(n0:ℤ)-n1-n3-d,(d:ℤ),(n3:ℤ)]:=by
 funext c
 fin_cases c
 .change (a 0:ℤ)=(n0:ℤ);omega
 .change (a 1:ℤ)=(n1:ℤ)-b;omega
 .change (a 2:ℤ)=(b:ℤ);omega
 .change (a 3:ℤ)=2097152-(n0:ℤ)-n1-n3-d;omega
 .change (a 4:ℤ)=(d:ℤ);omega
 .change (a 5:ℤ)=(n3:ℤ);omega
lemma uAAQ {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(cap: ∀ i,f.k i<=3)(tau:ℕ):
  (fun c=> (classCount f c:ℤ))=(nativeProfile d tau).counts:=by
 obtain ⟨a₀,a₁,a₂,a₃⟩:=ueQ d cap;obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩:=uASf f cap;have g:=c₁.trans (uqb.uDG9 f)
 have a:(uld.finiteOnes f).card=(uui d.D).card:=by
  have b:uld.finiteOnes f =
    (Finset.univ.filter fun i=> f.k i=1/\ueK.exceptional f i):=by
   simp only[uld.finiteOnes,ite_true]
  exact congrArg Finset.card (b.trans (uAVg d).1.symm)
 have exc:=ucu.uss d
 have e:(regular f).card<= count f.k 2:=by
  exact uBiE f.k (ueK.exceptional f)
 exact uBiJ (classCount f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (uui d.D).card
  (ucu.nativeExceptional d.D) (regular f).card d.D.n_sum_eq_N (u0L d.D)
  (e.trans (le_of_eq a₂.symm)) ((congrArg (fun n:ℕ=> n-(regular f).card) a₂).trans exc)
  (c₀.trans a₀.symm) (g.trans (congrArg₂ Nat.sub a₁.symm a)) (c₂.trans a) c₃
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
lemma uCTP {u₀ u₁:I->K} {q:ℕ}(p:Plan)(boost:p.boost=0)
  {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(cap:∀ i,f.k i<=3)(j:A6430<=Az.card)(g W:ℕ)(c:(p.tilt:ℤ)*g<=(p.tilt:ℤ)*G_val f.WF f.k Az)(width:(W:ℤ)=2*(((p.base:ℤ)+3*p.tilt)*A6430+(∑ i,(missed p f i:ℤ))+
    ((p.b:ℤ)+2*p.tilt)*(three f).card+(p.tilt:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:=by
 have l:=uld.uz9 d cap;rw[l] at c;let k:ℤ:=p.tilt;let a:ℤ:=(p.base:ℤ)+3*k;let b:ℤ:=(p.b:ℤ)+2*k
 have m (i:I):
    ((if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(missed p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  . have r:i∈three f↔f.k i=3:=by simp[three]
    have s:=cap i;simp only[r];unfold uoj.primary a b k
    interval_cases v:f.k i<;>norm_num[h,boost]<;>ring
  have n:i∉three f:=fun e=>h (uld.upI d e)
  simp[h,n]
 have o:((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(∑ i,(missed p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+ (three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only[m,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum]
 have agree:((A6430:ℤ)*a)<=(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast j) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ) by exact_mod_cast h
 rw[o,width];dsimp only[a,b,k] at agree ⊢;linarith only[c,agree]
end ProximityPrize.SubmissionBinaryLower.u9Q
end UnitZTilt64
