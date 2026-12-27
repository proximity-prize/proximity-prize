import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false

set_option linter.all false

section UnitExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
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
 ⟨d.D.W_F,tau,d.D.n0,d.D.n1,d.D.n3,B6407H16Total.nativeExceptional d.D,(nativeFiniteOneSites d.D).card⟩
def momentFormula (M:Fin 8→ℕ) (W T q h tau a:ℤ):ℤ:=
 (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
  tau*((T+1)*M 2-q*M 6-h*M 7)
def exteriorSlope6412 (M:Fin 8→ℕ) (T q h:ℤ):ℤ:=
 (T+1)*M 0-q*M 1-h*M 2
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end UnitExteriorPlanDefs6412

section UnitZ45ExteriorCommon49
namespace ProximityPrize.SubmissionBinaryLower.B6445Fast49
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
theorem moments_line6430 (M:Fin 8→ℕ) (q H h W T tau a k:ℤ):
  37*q*momentFormula M W (T-k*H) q h tau a =
   (42*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a +
   (H-5*q-h)*momentFormula M W (T-k*(42*q)) q 0 tau a +
   h*momentFormula M W (T-k*(42*q)) q (37*q) tau a:=by
 unfold momentFormula
 ring
private theorem ext_tail_at6430 {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (mid:(f.F.coeff 1).coeff 2=0) (i:I) (hi:i∈exceptionalSites f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (tailDegree f i) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^(tailPower f i)*L:=by
 obtain ⟨ord,ex⟩:=(Finset.mem_filter.mp hi).2
 rcases ord with one | two
 ·obtain ⟨L,n,cap,eq⟩:=exceptional_fibre f height i ex
  have h1:5-(2*f.k i-1)=tailDegree f i:=by simp[tailDegree,one]
  have h2:2*f.k i-1=tailPower f i:=by simp[tailPower,one]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
 ·obtain ⟨L,n,cap,eq⟩:=exceptional_two_of_zero_middle f height mid i two ex
  have h1:1=tailDegree f i:=by unfold tailDegree;rw[ite_eq_right (fun h=> by omega)]
  have h2:4=tailPower f i:=by unfold tailPower;rw[ite_eq_right (fun h=> by omega)]
  rw[h1] at cap
  rw[h2] at eq
  exact ⟨L,n,cap,eq⟩
private theorem ext_regular_sum_gen {u₀ u₁:I→K} {q:ℕ} (p:Plan) (hr:p.r=0)
  (f:Model u₀ u₁ q) (T H:ℕ):
  (∑ r: ↥(regular f),Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T+p.s*H))) =
   (∑ i: ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T+p.s*H))):=by
 classical
 rw[Finset.sum_coe_sort (regular f) (fun i:I=> Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T+p.s*H)))]
 rw[Finset.sum_coe_sort (regularSites f) (fun i:I=> Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)))]
 have sub:regular f ⊆ regularSites f:=fun i hi=> by
  obtain ⟨_,hk,hreg⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
 calc
  _ = ∑ i∈regular f,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):=by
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
    rw[hm];simp[B6402RegularSystem.Tests,B6402RegularSystem.Slice]
   ·exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim
theorem model_exterior_capture_gen {u₀ u₁:I→K} {q:ℕ}
  (p:Plan) (hr:p.r=0) (hs:1≤ p.s) (room:4≤ p.J+p.s) (old depthE:ℕ)
  (f:Model u₀ u₁ q)
  (mid:(f.F.coeff 1).coeff 2=0) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (hH:mixed q f.F≤ q*p.seed) (wf:wY-1≤ f.WF)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (jetFactor: ∀ u:Global K wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed),
   (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤ p.J →
   exteriorTests2 f.F rho depthE p.J (q*p.seed+p.s*mixed q f.F) u=0 →
   spatialEmbed6411 (rho^(2*depthE))∣resultant f.F (source q (q*p.seed) u) 1 p.s)
  (test:
   (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
    (∑ i: ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (q*p.seed+p.s*mixed q f.F))) +
    Fintype.card (ExceptionalRows49 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
    Fintype.card (ExteriorTests2 depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
    Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-f.WF) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
    Fintype.card (ExceptionalColumns49 (↥(exceptionalSites f)) p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ p.J+4*p.s ∧
   E.card≤2097152*mixed q f.F ∧
   (∀ j a,((Q.coeff j).coeff a).natDegree≤ q*p.seed+p.s*mixed q f.F) ∧
   weightedSupportDegree Q wY+2*p.b*(regular f).card ≤
    old+p.s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary p f i) (f.k i) p.s ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
    old<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 classical
 let R:= ↥(regular f)
 let E:= ↥(exceptionalSites f)
 let reg:R→I:=Subtype.val
 let ex:E→I:=Subtype.val
 choose L Ln Lb Lf using fun e:E=> ext_tail_at6430 f le_rfl mid e.val e.property
 have cover (i:I) (hi:i∈regular f): ∃ r:R,reg r=i∧p.b=p.b:=⟨⟨i,hi⟩,rfl,rfl⟩
 have mark (i:I) (n:missed p f i≠0):
   (∃ r:R,reg r=i∧p.b=missed p f i) ∨
    (∃ e:E,ex e=i∧missed p f (ex e)=missed p f i):=by
  rcases missed_site p f i n with r | e
  ·obtain ⟨_,h12,hreg⟩:=Finset.mem_filter.mp r
   rcases h12 with h1 | h2
   ·exact (n (by simp[missed,h1,hreg,hr])).elim
   ·have hm:missed p f i=p.b:=by simp[missed,h2,hreg]
    exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
  ·exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
 have budget:(∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed))) +
   (∑ r:R,Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (q*p.seed+p.s*mixed q f.F))) +
   Fintype.card (ExceptionalRows49 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val)) +
   Fintype.card (ExteriorTests2 depthE p.J p.s (q*p.seed+p.s*mixed q f.F) rho.natDegree) +
   Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (old+2*depthE*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d)) +
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F))) +
   Fintype.card (ExceptionalColumns49 E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)):=by
  rw[ext_regular_sum_gen p hr f (q*p.seed) (mixed q f.F),f.fw]
  exact test
 have cap:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩:=interpolate_cleared_exterior6419Z50
  (w:=wY) (W:=old+2*depthE*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed)
  (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s) (by decide) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
  (regular f) p.b f.k (primary p f) (missed p f) (fun _=> p.b) (fun e=> missed p f e.val)
  (fun e=> tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
  f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
  (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
  (fun r=> (Finset.mem_filter.mp r.property).2.1) (fun r=> (Finset.mem_filter.mp r.property).2.2)
  L (fun e=> tailDegree f e.val)
  (fun e=> (show tailDegree f e.val≤4 by unfold tailDegree;split_ifs<;>decide).trans room)
  Ln (fun e=> by unfold tailPower;split_ifs<;>decide) Lb Lf rho pn away depthE old
  rfl jetFactor (fun e=> (Finset.mem_filter.mp e.property).2.2) budget
 have card:Fintype.card R≤2097152:=by
  rw[Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
 exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩
theorem load_gen49 {J:Type} [Fintype J] [DecidableEq J] (k m:J→ℕ) (Az:Finset J)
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
theorem width_gen49 (p:Plan) (hb:1≤ p.base*A6430) {J:Type} [Fintype J] (m:J→ℕ) (point:J→Fin 6)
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
private theorem count_le49 {α:Type} [Fintype α] (k:α→ℕ) (p:α→Prop) [DecidablePred p]:
  (Finset.univ.filter (fun i=> k i=2∧¬ p i)).card≤(Finset.univ.filter fun i=> k i=2).card:=by
 exact Finset.card_le_card (fun i hi=> Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
private theorem counts_gen49 (cnt:Fin 6→ℕ) (n0 n1 n2 n3 e1 e2 reg:ℕ)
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
theorem counts_native6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (cap: ∀ i,f.k i≤3) (tau:ℕ):
  (fun c=> (classCount f c:ℤ))=(nativeProfile d tau).counts:=by
 obtain ⟨a₀,a₁,a₂,a₃⟩:=same_counts d cap
 obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩:=class_counts f cap
 have cOne:=c₁.trans (B6407LowTangent.regular_one_count f)
 have fin:(B6407BetaMarked.finiteOnes f).card=(nativeFiniteOneSites d.D).card:=by
  have b:B6407BetaMarked.finiteOnes f =
    (Finset.univ.filter fun i=> f.k i=1∧B6407LabelFibre.exceptional f i):=by
   simp only[B6407BetaMarked.finiteOnes,ite_true]
  exact congrArg Finset.card (b.trans (native_representative_marker_sites d).1.symm)
 have exc:=B6407H16Total.exceptional_eq_native d
 have regLe:(regular f).card≤ count f.k 2:=by
  exact count_le49 f.k (B6407LabelFibre.exceptional f)
 exact counts_gen49 (classCount f) d.D.n0 d.D.n1 d.D.n2 d.D.n3 (nativeFiniteOneSites d.D).card
  (B6407H16Total.nativeExceptional d.D) (regular f).card d.D.n_sum_eq_N (finiteOnes_le d.D)
  (regLe.trans (le_of_eq a₂.symm)) ((congrArg (fun n:ℕ=> n-(regular f).card) a₂).trans exc)
  (c₀.trans a₀.symm) (cOne.trans (congrArg₂ Nat.sub a₁.symm fin)) (c₂.trans fin) c₃
  (c₄.trans exc) (c₅.trans a₃.symm)
end ProximityPrize.SubmissionBinaryLower.B6445Fast49
end UnitZ45ExteriorCommon49

section UnitZTilt64
namespace ProximityPrize.SubmissionBinaryLower.B6445Fast49
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
/-- Increasing the primary requirement at the sites of orders zero and one
allows us to use the lower bound on the gap when checking the spatial load. -/
theorem load_tilt64 {u₀ u₁:I→K} {q:ℕ} (p:Plan) (boost:p.boost=0)
  {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (agreement:A6430≤Az.card) (g W:ℕ)
  (low:(p.tilt:ℤ)*g≤(p.tilt:ℤ)*G_val f.WF f.k Az)
  (width:(W:ℤ)=2*(((p.base:ℤ)+3*p.tilt)*A6430+(∑ i,(missed p f i:ℤ))+
    ((p.b:ℤ)+2*p.tilt)*(three f).card+(p.tilt:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:=by
 have charge:=B6407BetaMarked.charge_identity d cap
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
    unfold B6407ZeroMiddleHybrid.primary a b k
    interval_cases v:f.k i<;>norm_num[h,boost]<;>ring
  have neg:i∉three f:=fun e=>h (B6407BetaMarked.all_three_fits d e)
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
end ProximityPrize.SubmissionBinaryLower.B6445Fast49
end UnitZTilt64
