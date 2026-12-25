import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree

section Batch68GroupOfGradedTailInterpolation6407
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailDimension
open B6401QuotInterp
theorem exists_source_with_multipliers {K I J B:Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
  (source:(I→ K)→ₗ[K](J→ K)) (multipliers:(B→ K)→ₗ[K](J→ K))
  (injective:Function.Injective multipliers)
  (surplus:Fintype.card J<Fintype.card I+Fintype.card B):
  ∃ u:I→ K,u≠0∧∃ v:B→ K,source u=multipliers v:=by
 let L:(I⊕B→ K)→ₗ[K](J→ K):=
  {toFun:=fun v=> source (fun i=> v (.inl i))-multipliers (fun b=> v (.inr b))
   map_add':=by
    intro a b
    change source ((fun i=> a (.inl i))+(fun i=> b (.inl i)))-
      multipliers ((fun j=> a (.inr j))+(fun j=> b (.inr j)))=_
    rw[map_add,map_add]
    abel
   map_smul':=by
    intro a v
    change source (a • fun i=> v (.inl i))-multipliers (a • fun b=> v (.inr b))=_
    rw[map_smul,map_smul,smul_sub]
    rfl }
 have count:Fintype.card J< Fintype.card (I⊕B):=by simpa only [Fintype.card_sum] using surplus
 obtain ⟨w,hn,eq⟩:=exists_ne_zero_ker_linearMap L count
 let u (i:I):=w (.inl i)
 let v (b:B):=w (.inr b)
 have e:source u=multipliers v:=sub_eq_zero.mp eq
 refine ⟨u,?_ ,v,e⟩
 intro zero
 have ze:v=0:=injective (by rw[←e,zero,map_zero,map_zero])
 apply hn
 funext i
 cases i with
 | inl j=> exact congrFun zero j
 | inr b=> exact congrFun ze b
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailDimension
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailBox
open Polynomial
open scoped BigOperators
variable {K:Type*} [Field K]
def InBox (P:Polynomial K[X]) (D H:ℕ):Prop:=
 P.natDegree≤ D∧∀ j,(P.coeff j).natDegree≤ H
abbrev Box (D H:ℕ):=Fin (D+1) × Fin (H+1)
theorem box_mul {P Q:Polynomial K[X]} {D H d h:ℕ}
  (p:InBox P D H) (q:InBox Q d h):InBox (P*Q) (D+d) (H+h):=by
 refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
 intro j
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))
theorem box_pow {P:Polynomial K[X]} {D H:ℕ} (p:InBox P D H) (e:ℕ):
  InBox (P^e) (e*D) (e*H):=by
 induction e with
 | zero=>
  simp only[pow_zero,zero_mul]
  refine ⟨by simp,?_⟩
  intro j
  by_cases zj:j=0<;>simp[coeff_one,zj]
 | succ e ih=>
  simpa only [pow_succ,Nat.succ_mul] using box_mul ih p
noncomputable def decode {D H:ℕ} (v:Box D H→ K):Polynomial K[X]:=
 ∑ j:Fin (D+1),monomial j.val (∑ a:Fin (H+1),monomial a.val (v (j,a)))
private theorem decode_coeff {D H:ℕ} (v:Box D H→ K) (j:Fin (D+1)) (a:Fin (H+1)):
  ((decode v).coeff j.val).coeff a.val=v (j,a):=by
 classical
 unfold decode
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·rw[coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  ·simp
  ·intro i _ ne
   have h:i.val≠a.val:=fun e=> ne (Fin.ext e)
   simp[coeff_monomial,Finsupp.single_apply,h]
  ·exact fun n=> (n (Finset.mem_univ _)).elim
 ·intro i _ ne
  have h:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,h]
 ·exact fun n=> (n (Finset.mem_univ _)).elim
theorem decode_box {D H:ℕ} (v:Box D H→ K):InBox (decode v) D H:=by
 constructor
 ·unfold decode
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by have:=j.isLt;omega)
 ·intro n
  unfold decode
  rw[Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw[coeff_monomial,Finsupp.single_apply]
  split
  ·apply natDegree_sum_le_of_forall_le
   intro a _
   exact (natDegree_monomial_le _).trans (by have:=a.isLt;omega)
  ·simp
private theorem boxed_ext {D H:ℕ} {P Q:Polynomial K[X]}
  (p:InBox P D H) (q:InBox Q D H)
  (same: ∀ j:Fin (D+1),∀ a:Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val):
  P=Q:=by
 apply Polynomial.ext
 intro j
 by_cases high:D< j
 ·rw[coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
 apply Polynomial.ext
 intro a
 by_cases h:H< a
 ·rw[coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
 exact same ⟨j,by omega⟩ ⟨a,by omega⟩
theorem decode_injective (D H:ℕ):Function.Injective (decode (K:=K) (D:=D) (H:=H)):=by
 intro a b equal
 funext u
 rcases u with ⟨j,i⟩
 rw[←decode_coeff a j i,←decode_coeff b j i,equal]
noncomputable def mulRows (T:Polynomial K[X]) (D H d h:ℕ):
  (Box D H→ K)→ₗ[K](Box (D+d) (H+h)→ K) where
 toFun v i:=((decode v*T).coeff i.1.val).coeff i.2.val
 map_add' a b:=by
  have eq:decode (a+b)=decode a+decode b:=by
   unfold decode
   simp only[Pi.add_apply,map_add,Finset.sum_add_distrib]
  funext i
  simp only[eq,add_mul,coeff_add,Pi.add_apply]
 map_smul' a b:=by
  have eq:decode (a•b)=a•decode b:=by
   unfold decode
   simp only[Pi.smul_apply,Finset.smul_sum,smul_monomial]
  funext i
  simp only[eq,smul_mul_assoc,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
theorem mulRows_injective (T:Polynomial K[X]) (D H d h:ℕ) (nz:T≠0) (cap:InBox T d h):
  Function.Injective (mulRows T D H d h):=by
 intro a b same
 apply decode_injective D H
 apply mul_right_cancel₀ nz
 apply boxed_ext (box_mul (decode_box a) cap) (box_mul (decode_box b) cap)
 intro j i
 exact congrFun same (j,i)
theorem rectangle_deficit (D H d h:ℕ) (dd:d≤ D) (hh:h≤ H):
  (D+1)*(H+1)≤((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1):=by
 obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le dd
 obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 nlinarith only[Nat.zero_le (d*h)]
theorem exists_interpolant_with_tail_boxes {I J L:Type*} [Fintype I] [Fintype J] [Fintype L]
  (ord:(I→ K)→ₗ[K](J→ K)) (jet:L→(I→ K)→ₗ[K]Polynomial K[X])
  (tail:L→ Polynomial K[X]) (D H d h:L→ℕ)
  (ne: ∀ j,tail j≠0) (cap: ∀ j,InBox (tail j) (d j) (h j))
  (jets: ∀ j u,InBox (jet j u) (D j+d j) (H j+h j))
  (surplus:Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1)) <
   Fintype.card I+(∑ j,(D j+1)*(H j+1))):
  ∃ u:I→ K,u≠0∧ord u=0∧∀ j,tail j∣jet j u:=by
 classical
 let Rows:=J ⊕ (Σ j:L,Box (D j+d j) (H j+h j))
 let Extras:=Σ j:L,Box (D j) (H j)
 let left:(I→ K)→ₗ[K](Rows→ K):=
  {toFun:=fun u r=> match r with
    | .inl j=> ord u j
    | .inr ⟨j,a⟩=> ((jet j u).coeff a.1.val).coeff a.2.val
   map_add':=fun u v=> by
    funext r
    cases r<;>simp[Polynomial.coeff_add]
   map_smul':=fun c u=> by
    funext r
    cases r<;>simp[Polynomial.coeff_smul] }
 let right:(Extras→ K)→ₗ[K](Rows→ K):=
  {toFun:=fun u r=> match r with
    | .inl _=> 0
    | .inr ⟨j,a⟩=> mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) a
   map_add':=fun u v=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j)
      ((fun a=> u ⟨j,a⟩)+(fun a=> v ⟨j,a⟩)) b=_
     simp
   map_smul':=fun c u=> by
    funext r
    cases r with
    | inl j=> simp
    | inr j=>
     rcases j with ⟨j,b⟩
     change mulRows (tail j) (D j) (H j) (d j) (h j) (c • fun a=> u ⟨j,a⟩) b=_
     simp }
 have inj:Function.Injective right:=by
  intro u v e
  funext ⟨j,a⟩
  have equal:mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> u ⟨j,b⟩) =
    mulRows (tail j) (D j) (H j) (d j) (h j) (fun b=> v ⟨j,b⟩):=by
   funext b
   exact congrFun e (.inr ⟨j,b⟩)
  exact congrFun ((mulRows_injective (tail j) (D j) (H j) (d j) (h j) (ne j) (cap j)) equal) a
 have cards:Fintype.card Rows< Fintype.card I+Fintype.card Extras:=by
  simpa only [Rows,Extras,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using surplus
 obtain ⟨u,hu,v,eq⟩:=B6407GradedTailDimension.exists_source_with_multipliers left right inj cards
 refine ⟨u,hu,?_,?_⟩
 ·funext j
  exact congrFun eq (.inl j)
 ·intro j
  let b:Box (D j) (H j)→ K:=fun a=> v ⟨j,a⟩
  have equal:jet j u=decode b*tail j:=by
   apply boxed_ext (jets j u) (box_mul (decode_box b) (cap j))
   intro k a
   exact congrFun eq (.inr ⟨j,k,a⟩)
  refine ⟨decode b,?_⟩
  rw[equal,mul_comm]
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailBox
section
namespace ProximityPrize.SubmissionBinaryLower.B6407LabelFibre
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402FibreSlice P64LineOrder BCHKSSubstitutionVanish
open B6407HybridP64 (linePow eval_linePow)
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptional {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):Prop:=
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)=0
noncomputable def leading {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):K[X]:=
 (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff
private theorem lower {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (j:ℕ)
  (small:j<2*f.k i-1):
  (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).coeff j=0 ∧
   (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 1)).coeff j=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 have h:=biOrdGE_sf0_sf1_of_twOrdGE (by decide:0< wY) x y f.fc (f.ord i)
 rw[←f.eq] at h
 rw[ordinate_coeff,ordinate_coeff]
 exact ⟨h.1 0 j (by simpa using small),h.2 0 j (by simpa using small)⟩
theorem order_three_exceptional {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3):exceptional f i:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 1)
 have degree:g.natDegree≤4:=by
  change (taylor y (evalXAt (f.F.coeff 1) x)).natDegree≤4
  rw[natDegree_taylor]
  exact natDegree_map_le.trans f.quartic.le
 have zg:g=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases small:j<5
  ·exact (lower f i j (by simpa [three] using small)).2
  ·exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
 exact (taylor_eq_zero _ _).mp zg
theorem leading_ne {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):leading f i≠0:=by
 have h:=nonzero_slice (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  f.F f.irreducible f.slope exception
 apply leadingCoeff_ne_zero.mpr
 exact fun z=> h ((taylor_eq_zero _ _).mpr z)
theorem leading_seed_cap {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I):(leading f i).natDegree≤ H:=by
 let x:=BinaryIRSProfile.domain i
 let g:=evalXAt (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff g.natDegree
 change g.leadingCoeff.natDegree≤ H
 rw[←coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw[←map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff j=0
 ·simp[n]
 exact ((mixed_le_iff q H f.F).mp height 0 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem map_fibre {E:Type*} [Field E] (g:BiPoly (Polynomial E)) (x z:E):
  (evalXAt g x).map (evalRingHom z)=(specializeZ g z).map (evalRingHom x):=by
 apply Polynomial.ext
 intro j
 simpa only [evalXAt,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem slope_cap (F:ContactPoly (Polynomial K)) (z:K):
  (evalZContact F z).natDegree≤ F.natDegree:=natDegree_map_le
private theorem root_shift {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i) (z:K) (P:K[X])
  (van:evalContact (evalZContact f.F z) P=0):
  (((ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).map (evalRingHom z))).eval
   (P.eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let F:=evalZContact f.F z
 have deg:F.natDegree≤1:=(slope_cap f.F z).trans f.slope.le
 have h:=congrArg (Polynomial.eval x) ((B6407ScalarSecant.eval_linear F deg P).symm.trans van)
 have coeff (j:ℕ):F.coeff j=specializeZ (f.F.coeff j) z:=by
  simp only[F,evalZContact,specializeZ,coeff_map,Polynomial.coe_mapRingHom]
 have ev (j:ℕ):((F.coeff j).eval P).eval x=
   ((evalXAt (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x):=by
  rw[map_fibre,←coeff]
  exact (Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
 rw[eval_add,eval_mul,eval_zero,ev 0,ev 1] at h
 have ex:evalXAt (f.F.coeff 1) x=0:=exception
 rw[ex,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
 change ((taylor y (evalXAt (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
 simpa only [map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h
theorem tail_data {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree≤5-(2*f.k i-1)∧T.leadingCoeff=leading f i ∧
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
    =X^(2*f.k i-1)*T:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have nz:g≠0:=nonzero_slice x y f.F f.irreducible f.slope exception
 have gd:g.natDegree≤5:=by
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree≤5
  rw[natDegree_taylor]
  exact natDegree_map_le.trans (f.degree 0)
 have div:X^n∣g:=by
  rw[X_pow_dvd_iff]
  exact fun j small=> (lower f i j small).1
 obtain ⟨T,eq⟩:=div
 have nn:T≠0:=by intro e;exact nz (by rw[eq,e,mul_zero])
 have td:T.natDegree≤5-n:=by
  have d:=natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) nn
  rw[←eq,natDegree_X_pow] at d
  omega
 have gl:g.leadingCoeff=leading f i:=leadingCoeff_taylor _ _
 have tL:T.leadingCoeff=leading f i:=by
  rw[eq,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at gl
  exact gl
 exact ⟨T,td,tL,eq⟩
theorem tail_seed_cap {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q) (i:I)
  (height:mixed q f.F≤ H) (exception:exceptional f i) (T:Polynomial K[X])
  (tail:ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
   =X^(2*f.k i-1)*T) (j:ℕ):(T.coeff j).natDegree≤ H:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let n:=2*f.k i-1
 have eq:g=X^n*T:=tail
 have zero:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  have hz:evalXAt (f.F.coeff 1) x=0:=exception
  rw[hz,map_zero]
 have ep:(B6402PrimarySystem.localized x y f.fc).coeff 0=g.map Polynomial.C:=by
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
 have support:=B6402LocalInput.factor_series (by decide:0< wY) x y
  (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq height f.degree 0
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a high
 by_contra hn
 have h3:P64Found.c3 ((B6402PrimarySystem.localized x y f.fc).coeff 0) 0 (j+n) a≠0:=by
  rw[ep,P64Found.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
   if_pos (by omega:n≤ j+n),Nat.add_sub_cancel]
  exact hn
 have sz:=support.seed 0 (j+n) a h3
 simp only[one_mul,zero_mul,zero_add] at sz
 omega
theorem ordinate_alternative {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (exception:exceptional f i):
  ∃ T:Polynomial K[X],T.natDegree≤5-(2*f.k i-1)∧T.leadingCoeff=leading f i ∧
   ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)=X^(2*f.k i-1)*T ∧
   ∀ z:K,(leading f i).eval z≠0 →
    (T.map (evalRingHom z))≠0 ∧
    ∀ P:K[X],evalContact (evalZContact f.F z) P=0 →
     P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i ∨
     (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(u₀ i+z^q*u₁ i))=0:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 obtain ⟨T,td,tL,eq⟩:=tail_data f i exception
 refine ⟨T,td,tL,eq,?_⟩
 intro z zne
 have tz:T.map (evalRingHom z)≠0:=by
  intro e
  have h:=congrArg (fun p:K[X]=> p.coeff T.natDegree) e
  rw[coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
  exact zne h
 refine ⟨tz,?_⟩
 intro P hp
 by_cases fit:P.eval x=y.eval z
 ·exact Or.inl (by simpa only [y,eval_linePow] using fit)
 ·right
  have root:=root_shift f i exception z P hp
  change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at root
  rw[show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at root
  exact (by
   simpa only [y,eval_linePow] using
    (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr fit)))
theorem order_three_fits {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (i:I)
  (three:f.k i=3) (z:K) (good:(leading f i).eval z≠0)
  (P:K[X]) (root:evalContact (evalZContact f.F z) P=0):
  P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
 obtain ⟨T,td,_,_,holds⟩:=ordinate_alternative f i (order_three_exceptional f i three)
 obtain ⟨nz,alt⟩:=holds z good
 rcases alt P root with ok|bad
 ·exact ok
 have d:(T.map (evalRingHom z)).natDegree=0:=Nat.eq_zero_of_le_zero
  (natDegree_map_le.trans (by simpa [three] using td))
 have identity:=eq_C_of_natDegree_eq_zero d
 rw[identity,eval_C] at bad
 exact False.elim (nz (by rw[identity,bad,Polynomial.C_0]))
theorem seed_union_bound {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (sites:Finset I) (ex: ∀ i∈sites,exceptional f i)
  (labels:Finset K):
  (sites.biUnion fun i=> labels.filter fun z=> (leading f i).eval z=0).card≤ sites.card*H:=by
 classical
 calc
  _ ≤ ∑ i∈sites,(labels.filter fun z=> (leading f i).eval z=0).card:=Finset.card_biUnion_le
  _ ≤ ∑ _i∈sites,H:=by
   apply Finset.sum_le_sum
   intro i hi
   have sub:(labels.filter fun z=> (leading f i).eval z=0)⊆(leading f i).roots.toFinset:=by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (leading_ne f i (ex i hi))).mpr (Finset.mem_filter.mp hz).2)
   exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (leading_seed_cap f height i)))
  _=_:=by simp
end ProximityPrize.SubmissionBinaryLower.B6407LabelFibre
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailRoot
open Polynomial B6401ContactKerD BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
theorem local_tail_root {A R:Type*} [CommSemiring A] [CommSemiring R]
  (Q:Polynomial A) (phi:A→+*R) (x:R) (tail:A) (s:ℕ)
  (root:x∣phi tail) (jet: ∀ l< s,tail^(s-l)∣Q.coeff l):
  x^s∣Q.eval₂ phi x:=by
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
 apply Finset.dvd_sum
 intro l _
 by_cases low:l< s
 ·have c:x^(s-l)∣phi (Q.coeff l):=by
   apply (pow_dvd_pow_of_dvd root _).trans
   simpa only [map_pow] using _root_.map_dvd phi (jet l low)
  have m:=mul_dvd_mul c (dvd_refl (x^l))
  rw[←pow_add,show s-l+l=s by omega] at m
  exact m
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt low)) _
private theorem swapped_eval {K:Type*} [Field K] (G:BiPoly (Polynomial K))
  (z:K) (P:K[X]):
  (Polynomial.Bivariate.swap G).eval₂
    (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X=triEval G z P:=by
 induction G using Polynomial.induction_on' with
 | add p q pih qih=>
  rw[map_add,eval₂_add,pih,qih]
  simp[triEval]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add a b ah bh=>
   rw[map_add,map_add,eval₂_add,ah,bh]
   simp[triEval]
  | monomial i a=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
    Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
   rw[←C_mul_X_pow_eq_monomial]
   ac_rfl
theorem root_of_shifted_tail {K:Type*} [Field K] (G:BiPoly (Polynomial K)) (x z:K)
  (y P:K[X]) (T:Polynomial K[X]) (s:ℕ)
  (root:(T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
  (jet: ∀ l< s,T^(s-l)∣(Polynomial.Bivariate.swap (P64LineOrder.lineShift G x y)).coeff l):
  (X-C x)^s∣triEval G z P:=by
 let V:=P.comp (X+C x)-C (y.eval z)
 let phi:Polynomial K[X]→+*K[X]:=eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
 have rt:(X:K[X])∣phi T:=by
  apply Polynomial.X_dvd_iff.mpr
  have ep:phi T=((T.map (evalRingHom z)).map Polynomial.C).eval V:=by
   dsimp only[phi]
   rw[Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
  rw[ep,coeff_zero_eq_eval_zero]
  have ev:=Polynomial.eval_map_apply (p:=(T.map (evalRingHom z)).map
   (Polynomial.C:K→+*K[X])) (evalRingHom (0:K)) V
  have mm:(((T.map (evalRingHom z)).map (Polynomial.C:K→+*K[X])).map (evalRingHom 0)) =
    (T.map (evalRingHom z)):=by
   have e:(evalRingHom (0:K)).comp (Polynomial.C:K→+*K[X])=RingHom.id K:=by ext a;simp
   rw[map_map,e,Polynomial.map_id]
  rw[mm,Polynomial.coe_evalRingHom] at ev
  rw[←ev]
  simpa only [V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using root
 have h:=local_tail_root (Polynomial.Bivariate.swap (P64LineOrder.lineShift G x y)) phi X T s rt jet
 have hs:(X:K[X])^s∣triEval (P64LineOrder.lineShift G x y) z V:=
  (swapped_eval (P64LineOrder.lineShift G x y) z V) ▸ h
 have eq:=specializeZ_shift G (C x) y z
 rw[eval_C] at eq
 have comp_eq:=comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
 rw[←eq] at comp_eq
 have comp:(triEval G z P).comp (X+C x)=triEval (P64LineOrder.lineShift G x y) z V:=comp_eq
 rw[←comp] at hs
 let ψ:K[X]→+*K[X]:=compRingHom (X-C x)
 have d:=_root_.map_dvd ψ hs
 change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
 simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d
private theorem sum_on {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (a:ℕ):
  (∑ i:I,if i∈S then a else 0)=S.card*a:=by
 rw[←Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i;simp,Finset.sum_const]
 simp
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I→ K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m s W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I→ Polynomial K[X])
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,P64LineOrder.OrdGE G (x i) (y i)
   (m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0)))
  (jets: ∀ i∈tailSites,∀ l< s,(tails i)^(s-l)∣
   (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit →
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree≤ W)
  (load:W< m*fit.card+s*(tailSites.card+3*forcedSites.card)):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then s else 0)+
  (if i∈forcedSites then 3*s else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  ·have r:=P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   change power i≤(triEval G z P).rootMultiplicity (x i)
   rw[show power i=m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0) by
    simp only[power,ite_eq_left h]]
   exact r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  ·simpa only [power,ite_eq_right h,ite_eq_right hf,ite_eq_left t,zero_add,add_zero] using
    root_of_shifted_tail G (x i) z (y i) P (tails i) s (miss i t h) (jets i t)
  ·simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+s*(tailSites.card+3*forcedSites.card):=by
  simp only[power,Finset.sum_add_distrib,sum_on]
  ring
 rw[tall] at cap
 exact (not_le_of_gt load) cap
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailRoot
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailSource
open Polynomial B6401ContactKerD B6401ResLineOrd BCHKSSubstitutionVanish
open B6407GradedTailBox (Box InBox)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev Columns (w q W T d:ℕ):=
 Σ j:Fin (d+1),Box (W-w*j.val) (T-q*j.val)
theorem column_count (w q W T d:ℕ):
  Fintype.card (Columns w q W T d)=
   ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1):=by
 simp only[Columns,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=> (W-w*j+1)*(T-q*j+1)) (d+1)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def poly {w q W T d:ℕ} (v:Columns w q W T d→ K):BiPoly (Polynomial K):=
 ∑ j:Fin (d+1),monomial j.val (B6407GradedTailBox.decode
  (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩))
private theorem poly_coeff {w q W T d:ℕ} (v:Columns w q W T d→ K) (j:Fin (d+1)):
  (poly v).coeff j.val=B6407GradedTailBox.decode (fun i=> v ⟨j,i⟩):=by
 classical
 unfold poly
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
 ·simp
 ·intro i _ ne
  have n:i.val≠j.val:=fun e=> ne (Fin.ext e)
  simp[coeff_monomial,Finsupp.single_apply,n]
 ·exact fun h=> (h (Finset.mem_univ _)).elim
theorem poly_injective (w q W T d:ℕ):Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)):=by
 intro a b eq
 funext ⟨j,i⟩
 have e:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff j.val) eq
 rw[poly_coeff,poly_coeff] at e
 exact congrFun (B6407GradedTailBox.decode_injective _ _ e) i
theorem poly_degree {w q W T d:ℕ} (v:Columns w q W T d→ K):(poly v).natDegree≤ d:=by
 unfold poly
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
theorem poly_solve_degrees {w q W T d:ℕ} (v:Columns w q W T d→ K) (spatial:w*d≤ W):
  (∀ y x,(((poly v).coeff y).coeff x).natDegree≤ T) ∧
   (∀ y x,((poly v).coeff y).coeff x≠0→x+w*y≤ W):=by
 have small (y x:ℕ) (h:y≤ d):
   ((poly v).coeff y).natDegree≤ W-w*y∧(((poly v).coeff y).coeff x).natDegree≤ T-q*y:=by
  let j:Fin (d+1):=⟨y,by omega⟩
  have cap:=B6407GradedTailBox.decode_box (D:=W-w*j.val) (H:=T-q*j.val) (fun i=> v ⟨j,i⟩)
  rw[←poly_coeff v j] at cap
  exact ⟨cap.1,cap.2 x⟩
 have large (y:ℕ) (h:d< y):(poly v).coeff y=0:=
  coeff_eq_zero_of_natDegree_lt ((poly_degree v).trans_lt h)
 constructor
 ·intro y x
  rcases le_or_gt y d with h | h
  ·exact (small y x h).2.trans (Nat.sub_le ..)
  ·simp[large y h]
 ·intro y x ne
  have h:y≤ d:=by by_contra r;exact ne (by simp[large y (by omega)])
  have weight:w*y≤ W:=(Nat.mul_le_mul_left w h).trans spatial
  have hd:=(le_natDegree_of_ne_zero ne).trans (small y x h).1
  omega
noncomputable def polyLinear (w q W T d:ℕ):
  (Columns w q W T d→ K)→ₗ[K]BiPoly (Polynomial K) where
 toFun:=poly
 map_add' a b:=by
  simp only[poly,B6407GradedTailBox.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[poly,B6407GradedTailBox.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]
private theorem shift_spatial_seed {D H:ℕ} (p:Polynomial K[X]) (b:InBox p D H) (x:K) (i:ℕ):
  ((p.comp (X+C (C x))).coeff i).natDegree≤ H:=by
 change ((taylor (C x) p).coeff i).natDegree≤ H
 rw[p.as_sum_range,map_sum,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro j _
 rw[taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 rw[←map_pow]
 have r:(C (x^(j-i))*(j.choose i:K[X])).natDegree=0:=by
  rw[←map_natCast (Polynomial.C:K→+*K[X]),←C_mul,natDegree_C]
 exact natDegree_mul_le.trans (by rw[r,add_zero];exact b.2 j)
private theorem shift_term_seed {w q W T d:ℕ} (v:Columns w q W T d→ K)
  (x:K) (y:K[X]) (hy:y.natDegree≤ q) (seed:q*d≤ T) (j:Fin (d+1)) (l i:ℕ):
  (((lineShiftHom x y) (monomial j.val (B6407GradedTailBox.decode
   (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree≤ T-q*l:=by
 let g:=B6407GradedTailBox.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k=> v ⟨j,k⟩)
 have h:InBox g (W-w*j.val) (T-q*j.val):=B6407GradedTailBox.decode_box _
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,lineShiftHom_C,lineShiftHom_X,coeff_C_mul,coeff_X_add_C_pow]
 have cchoose (a:ℕ):(a:Polynomial K[X])=C (C (a:K)):=by
  rw[map_natCast,map_natCast]
 rw[cchoose,←map_pow,←C_mul,coeff_mul_C]
 by_cases high:j.val< l
 ·rw[Nat.choose_eq_zero_of_lt high]
  simp
 have le:=shift_spatial_seed g h x i
 have ye:(y^(j.val-l)*(C (j.val.choose l:K))).natDegree≤(j.val-l)*q:=by
  apply natDegree_mul_le.trans
  rw[natDegree_C,add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
 apply natDegree_mul_le.trans
 have jcap:q*j.val≤ T:=(Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans seed
 have sub:=Nat.add_le_add le ye
 have eq:(T-q*j.val)+(j.val-l)*q=T-q*l:=by
  rw[mul_comm (j.val-l),Nat.mul_sub_left_distrib]
  have h:=Nat.mul_le_mul_left q (Nat.le_of_not_gt high)
  omega
 exact sub.trans eq.le
theorem shifted_seed_cap {w q W T d:ℕ} (v:Columns w q W T d→ K)
  (x:K) (y:K[X]) (hy:y.natDegree≤ q) (seed:q*d≤ T) (l i:ℕ):
  ((((P64LineOrder.lineShift (poly v) x y).coeff l).coeff i)).natDegree≤ T-q*l:=by
 rw[←lineShiftHom_apply,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 exact natDegree_sum_le_of_forall_le _ _ (fun j _=> shift_term_seed v x y hy seed j l i)
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailSource
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailInterpolation
open Polynomial B6401ContactKerD B6407GradedTailSource
open B6407GradedTailBox (InBox box_pow exists_interpolant_with_tail_boxes rectangle_deficit)
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
abbrev OrdRows {I:Type*} (r:I→ℕ) (q T:ℕ):=
 Σ i:I,Σ j:Fin (r i),Fin (r i-j.val) × Fin (T-q*j.val+1)
theorem ord_row_count {I:Type*} [Fintype I] (r:I→ℕ) (q T:ℕ):
  Fintype.card (OrdRows r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1):=by
 simp only[OrdRows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 apply Finset.sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (fun j=> (r i-j)*(T-q*j+1)) (r i)
private theorem coeff_swap {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
variable {K:Type*} [Field K] [CharP K 2]
private theorem shifted_degree {w q W T d:ℕ} (v:Columns w q W T d→ K)
  (x:K) (y:K[X]):(P64LineOrder.lineShift (poly v) x y).natDegree≤ d:=by
 change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree≤ d
 apply natDegree_map_le.trans
 rw[natDegree_taylor]
 exact poly_degree v
theorem jet_box {w q W T d:ℕ} (v:Columns w q W T d→ K)
  (x:K) (y:K[X]) (hy:y.natDegree≤ q) (hseed:q*d≤ T) (l:ℕ):
  InBox ((Polynomial.Bivariate.swap (P64LineOrder.lineShift (poly v) x y)).coeff l) d T:=by
 constructor
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[coeff_swap,coeff_eq_zero_of_natDegree_lt ((shifted_degree v x y).trans_lt hj),coeff_zero]
 ·intro j
  rw[coeff_swap]
  exact (shifted_seed_cap v x y hy hseed j l).trans (Nat.sub_le _ _)
noncomputable def swappedShift (x:K) (y:K[X]):
  BiPoly (Polynomial K)→ₗ[K]BiPoly (Polynomial K):=
 ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
  (P64C6Flat.lineShiftLM x y)
theorem order_from_rows {w q W T d r:ℕ} (v:Columns w q W T d→ K)
  (x:K) (y:K[X]) (hy:y.natDegree≤ q) (seed:q*d≤ T)
  (zero: ∀ (j:Fin r) (i:Fin (r-j.val)) (a:Fin (T-q*j.val+1)),
   (((P64LineOrder.lineShift (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0):
  P64LineOrder.OrdGE (poly v) x y r:=by
 intro i j hj
 apply Polynomial.ext
 intro a
 rw[coeff_zero]
 by_cases large:T-q*j< a
 ·exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap v x y hy seed j i).trans_lt large)
 ·have jn:j< r:=by omega
  have in':i< r-j:=by omega
  have an:a< T-q*j+1:=by omega
  exact zero ⟨j,jn⟩ ⟨i,in'⟩ ⟨a,an⟩
theorem interpolate {I:Type*} [Fintype I] {w q W T d s H:ℕ}
  (x:I→ K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q) (r:I→ℕ)
  (E:Finset I) (tail:I→ Polynomial K[X])
  (nonzero: ∀ i∈E,tail i≠0)
  (bounded: ∀ i∈E,InBox (tail i) 2 H)
  (span:w*d≤ W) (seed:q*d≤ T)
  (width:2*s≤ d) (height:H*s≤ T)
  (fee:Fintype.card (OrdRows r q T)+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0∧G.natDegree≤ d ∧
   (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
   (∀ z (P:K[X]),P.natDegree≤ w→(triEval G z P).natDegree≤ W) ∧
   P64Caps.Weighted.weightedSupportDegree G w≤ W ∧
   (∀ i,P64LineOrder.OrdGE G (x i) (y i) (r i)) ∧
   ∀ i∈E,∀ l< s,(tail i)^(s-l)∣(Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=E × Fin s
 let b (j:L):=s-j.2.val
 let dh (j:L):=2*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-dh j
 let ZH (j:L):=T-sh j
 have bd (j:L):dh j≤ d:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans width
 have bs (j:L):sh j≤ T:=(Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
 have completeD (j:L):D j+dh j=d:=Nat.sub_add_cancel (bd j)
 have completeH (j:L):ZH j+sh j=T:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀→ K)→ₗ[K]BiPoly (Polynomial K):=
  (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀→ K)→ₗ[K](R₀→ K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J (j:L):(C₀→ K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm 2,Nat.mul_comm H] using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀→ K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  rw[completeD,completeH]
  exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1)+b j*(2*(T+1)+H*(d+1)):=by
  rw[completeD,completeH]
  calc
   _≤(D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1):=
    rectangle_deficit d T (dh j) (sh j) (bd j) (bs j)
   _=_:=by dsimp only[dh,sh];ring
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 simp only[Finset.sum_add_distrib,←Finset.sum_mul] at all
 have sites:(∑ j:L,b j)=E.card*(∑ l:Fin s,(s-l.val)):=by
  rw[Fintype.sum_prod_type]
  simp[L,b,nsmul_eq_mul]
 rw[sites] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+E.card*(∑ l:Fin s,(s-l.val))*(2*(T+1)+H*(d+1))<
    Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=exists_interpolant_with_tail_boxes O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀→ K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (poly_injective w q W T d (h.trans pzero.symm)),poly_degree v,
  (poly_solve_degrees v span).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap (poly v) z P w W hp (poly_solve_degrees v span).2
 ·unfold P64Caps.Weighted.weightedSupportDegree
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(poly_solve_degrees v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 ·intro i
  apply order_from_rows v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  exact vjets (⟨i,hi⟩,⟨l,ls⟩)
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailInterpolation
end
end
end Batch68GroupOfGradedTailInterpolation6407

section Batch68TipBranch60
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
structure Deck (L:Type*) where
 keys:Finset (List L)
 wt:List L → ℕ
 pos:∀e∈keys,e≠[]
 unit:∀e∈keys,10000≤ wt e∧5∣wt e
variable {L:Type*} [Field L] [CharP L 2]
noncomputable def Deck.cost (d:Deck L):ℕ := ∑k∈d.keys,(d.wt k)^2
noncomputable def Deck.reward (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then d.wt k else 0
noncomputable def Deck.count (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then 1 else 0
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
namespace N47
noncomputable abbrev ι:K →+* L:=algebraMap K L
noncomputable abbrev x (i:I):=ι (BinaryIRSProfile.domain i)
noncomputable abbrev y (D:KerD45Data) (i:I):=ι (D.y i)
noncomputable abbrev a (D:KerD45Data) (i:I):=ι ((D.gj 2).eval (BinaryIRSProfile.domain i))
noncomputable abbrev f (D:KerD45Data):BiPoly L:=D.f0.map (mapRingHom ι)
noncomputable abbrev h (D:KerD45Data):BiPoly L:=D.f1.map (mapRingHom ι)
abbrev H (D:KerD45Data):=D.W_F-1048574
abbrev R (D:KerD45Data):=4*D.W_F+5*H D-20*1048575
noncomputable abbrev sf (D:KerD45Data) (i:I):=shiftBi (x i) (y D i) (f D)
noncomputable abbrev sh (D:KerD45Data) (i:I):=shiftBi (x i) (y D i) (h D)
end N47
open N47
structure ChartNative47 (D:KerD45Data):Prop where
 fc:(f D).natDegree≤5
 hc:(h D).natDegree=4
 rn:resultant (f D) (h D) 5 4≠0
 rd:(resultant (f D) (h D) 5 4).natDegree≤ R D
 fw:WeightedCap 1048575 D.W_F (f D)
 hw:WeightedCap 1048575 (H D) (h D)
 inf:residue (infinityChart 1048575 D.W_F (f D))≠0∨residue (infinityChart 1048575 (H D) (h D))≠0
 prim:∀z:L,residue (shiftBi z 0 (f D))≠0∨residue (shiftBi z 0 (h D))≠0
 low:∀i:I,D.k i≤1 → ∃m:ℕ,(m=2*D.k i-1∨m=2*D.k i) ∧
  OrdinaryOrder (sf D i) m∧OrdinaryOrder (sh D i) m ∧
  (¬OrdinaryOrder (sf D i) (m+1)∨¬OrdinaryOrder (sh D i) (m+1))
 hodd:∀(i:I) (j:ℕ),j%2=1 → (sh D i).coeff j=0
 fodd:∀(i:I) (a b:ℕ),a%2=1 → b%2=1 → ((sf D i).coeff b).coeff a=0
 two:∀i:I,D.k i=2 → residue (sh D i)=monomial 4 (a D i) ∧
  OrdinaryOrder (sf D i) 3∧OrdinaryOrder (sh D i) 3 ∧
  OrdinaryOrder (corrected (sf D i) (sh D i)) 5 ∧
  (¬OrdinaryOrder (sf D i) 5∨¬OrdinaryOrder (sh D i) 5)
 fr:∀i:I,residue (sh D i)=0 → residue (sf D i)≠0
 fe:∀(i:I) (j:ℕ),(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative
 ec:∀(i:I) (j:ℕ),((sf D i).coeff (2*j)).derivative=0
 three:∀i:I,D.k i=3 → OrdinaryOrder (sh D i) 5∧¬OrdinaryOrder (sh D i) 6 ∧
  OrdinaryOrder (corrected (sf D i) (sh D i)) 7
 force:∀i:I,D.k i=3 → ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative →
  P.eval (x i)=y D i
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
section
theorem raw_deck47 (E:List (Event L)) (distinct:E.Pairwise (fun x y=>x.1≠y.1))
  (pos:∀e∈E,0< e.2) (nonempty:∀e∈E,e.1≠[]) :
  ∃ d:Deck L,d.cost=10000^2*eventCost E ∧
   (∀P:L[X],d.reward P=10000*eventReward E P∧d.count P≤eventReward E P) ∧
   (∀k,k∈d.keys↔∃ n,(k,n)∈E)∧(∀e∈E,d.wt e.1=10000*e.2):=by
 induction E with
 | nil =>
  refine ⟨⟨∅,fun _=>0,by simp,by simp⟩,?_⟩
  simp[Deck.cost,Deck.count,Deck.reward,eventReward,eventCost]
 | cons e E ih =>
  obtain ⟨diff,rest⟩:=List.pairwise_cons.mp distinct
  obtain ⟨d,c,r,key,wt⟩:=ih rest (fun j hj => pos j (List.mem_cons_of_mem _ hj))
   (fun j hj => nonempty j (List.mem_cons_of_mem _ hj))
  have no:e.1 ∉ d.keys:=by
   intro h
   obtain ⟨n,hn⟩:=(key e.1).mp h
   exact diff _ hn rfl
  let w (k:List L):=if k=e.1 then 10000*e.2 else d.wt k
  have old (k:List L) (hk:k∈d.keys):w k=d.wt k:=by
   exact if_neg (by rintro rfl; exact no hk)
  have new:w e.1=10000*e.2:=if_pos rfl
  have base:=pos e (List.mem_cons_self ..)
  let d':Deck L:={
   keys:=insert e.1 d.keys
   wt:=w
   pos:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·exact nonempty _ (List.mem_cons_self ..)
    ·exact d.pos _ hk
   unit:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·rw[new]
     exact ⟨by omega,⟨2000*e.2,by ring⟩⟩
    ·rw[old k hk]
     exact d.unit _ hk }
  refine ⟨d',?_,?_,?_,?_⟩
  ·have h:(∑k∈d.keys,(w k)^2)=d.cost :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   change (∑k∈insert e.1 d.keys,(w k)^2)=_
   rw[Finset.sum_insert no,h,new,c]
   simp only[eventCost,List.map_cons,List.sum_cons]
   ring
  ·intro P
   have h:(∑k∈d.keys,if keyMatches k P then w k else 0)=d.reward P :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   obtain ⟨rr,dc⟩:=r P
   have z:eventReward (e::E) P=(if keyMatches e.1 P then e.2 else 0)+eventReward E P:=rfl
   constructor
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then w k else 0)=_
    rw[Finset.sum_insert no,h,new,rr,z]
    split_ifs<;>ring
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then 1 else 0)≤_
    rw[Finset.sum_insert no,z]
    unfold Deck.count at dc
    split_ifs<;>omega
  ·intro k
   change k∈insert e.1 d.keys↔_
   rw[Finset.mem_insert,key]
   constructor
   ·rintro (rfl | ⟨n,hn⟩)
    ·exact ⟨e.2,List.mem_cons_self ..⟩
    ·exact ⟨n,List.mem_cons_of_mem _ hn⟩
   ·rintro ⟨n,hn⟩
    rcases List.mem_cons.mp hn with he | hn
    ·exact Or.inl (congrArg Prod.fst he)
    ·exact Or.inr ⟨n,hn⟩
  ·intro j hj
   change w j.1=_
   rcases List.mem_cons.mp hj with rfl | hj
   ·exact new
   ·exact (old _ ((key j.1).mpr ⟨j.2,hj⟩)).trans (wt _ hj)
end
namespace Deck
noncomputable def overlay (d e:Deck L):Deck L where
 keys:=d.keys ∪ e.keys
 wt:=fun k => (if k∈d.keys then d.wt k else 0)+(if k∈e.keys then e.wt k else 0)
 pos:=by
  intro k hk
  rcases Finset.mem_union.mp hk with h|h
  ·exact d.pos _ h
  ·exact e.pos _ h
 unit:=by
  intro k hk
  constructor
  ·rcases Finset.mem_union.mp hk with h|h
   ·rw[if_pos h]
    exact (d.unit _ h).1.trans (Nat.le_add_right _ _)
   ·rw[if_pos h]
    exact (e.unit _ h).1.trans (Nat.le_add_left _ _)
  ·refine dvd_add ?_ ?_
   ·split_ifs with h
    ·exact (d.unit _ h).2
    ·exact dvd_zero 5
   ·split_ifs with h
    ·exact (e.unit _ h).2
    ·exact dvd_zero 5
theorem sum_extend {J:Type*} {s t:Finset J} (h:s⊆t) (f:J→ℕ) :
  (∑k∈t,if k∈s then f k else 0)=∑k∈s,f k:=by
 rw[← Finset.sum_filter]
 have u:t.filter (fun k=> k∈s)=s:=by
  ext k
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun x=>h x)
 rw[u]
theorem overlay_cost (d e:Deck L) :
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,if k∈d.keys then d.wt k*e.wt k else 0):=by
 unfold cost
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>(d.wt k)^2),←sum_extend b (fun k=>(e.wt k)^2),
   ←sum_extend b (fun k=>if k∈d.keys then d.wt k*e.wt k else 0),Finset.mul_sum,
   ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem overlay_reward (d e:Deck L) (P:L[X]) :
  (d.overlay e).reward P=d.reward P+e.reward P:=by
 unfold reward
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>if keyMatches k P then d.wt k else 0),
   ←sum_extend b (fun k=>if keyMatches k P then e.wt k else 0),←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem overlay_count (d e:Deck L) (P:L[X]) :
  (d.overlay e).count P≤ d.count P+e.count P:=by
 unfold count
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>if keyMatches k P then 1 else 0),
   ←sum_extend b (fun k=>if keyMatches k P then 1 else 0),←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k hk
 rcases Finset.mem_union.mp hk with h|h
 ·rw[if_pos h]
  exact Nat.le_add_right _ _
 ·rw[if_pos h]
  exact Nat.le_add_left _ _
end Deck
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Tip52
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
section
set_option maxHeartbeats 650000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
private theorem span60 (H T U:L[X]) (m:ℕ) (v:(X:L[X])^m∣H) (un:U.eval 0≠0)
  (eq:(H*T).derivative=T^2*U):(X:L[X])^(m-1)∣T:=by
 by_cases z:T=0
 ·rw[z];exact dvd_zero _
 have n:U≠0:=by intro h;apply un;simp[h]
 let j:=rootMultiplicity 0 T
 have r:(X:L[X])^j∣T:=by simpa using (le_rootMultiplicity_iff z).mp (le_rfl:j≤_)
 have d:(X:L[X])^(m+j)∣H*T:=by rw[pow_add];exact mul_dvd_mul v r
 have t:(X:L[X])^(m+j-1)∣(H*T).derivative:=by
  obtain ⟨q,e⟩:=d
  rw[e,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 rw[eq] at t
 have a:=(le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero 2 z) n) (a:=0)).mpr
    (show (X-C 0)^(m+j-1)∣T^2*U by simpa using t)
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 z) n),rootMultiplicity_eq_zero un,pow_two,rootMultiplicity_mul (mul_ne_zero z z)] at a
 exact dvd_trans (pow_dvd_pow _ (show m-1≤j by unfold j at *;omega)) r
theorem meet60 (f h:BiPoly L) (fc:f.natDegree≤5) (hc:h.natDegree≤5)
  (hodd:∀j:ℕ,j%2=1→h.coeff j=0)
  (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (P Q:L[X]) (pg:f.eval P=h.eval P*P.derivative) (qg:f.eval Q=h.eval Q*Q.derivative)
  (p0:P.eval 0=0) (q0:Q.eval 0=0) (unit:(f.coeff 2).coeff 0≠(h.coeff 2).coeff 0*Q.coeff 1)
  (m:ℕ) (v:(X:L[X])^m∣h.eval P):(X:L[X])^(m-1)∣Q-P:=by
 rw[CharTwo.sub_eq_add]
 let U:=f.coeff 2+f.coeff 3*Q+(f.coeff 4+f.coeff 5*Q)*(Q+P)^2+(h.coeff 2+h.coeff 4*(Q+P)^2)*Q.derivative
 refine span60 (h.eval P) _ U m v ?_ ?_
 ·simp only[U,eval_add,eval_mul,eval_pow,q0,p0,zero_add,mul_zero,add_zero,ne_eq,←coeff_zero_eq_eval_zero,coeff_derivative]
  simpa [←CharTwo.sub_eq_add,sub_eq_zero] using unit
 have he (T:L[X]):h.eval T=h.coeff 0+h.coeff 2*T^2+h.coeff 4*T^4:=by
  rw[eval_eq_sum_range' (n:=6) (by omega)]
  simp[Finset.sum_range_succ,hodd 1 rfl,hodd 3 rfl,hodd 5 rfl]
 have hp:(h.eval P).derivative=f.coeff 1+f.coeff 3*P^2+f.coeff 5*P^4:=by
  have d2:(P^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have d4:(P^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul,pow_two (P^2),derivative_mul];simp[d2]
  rw[he,derivative_add,derivative_add,derivative_mul,derivative_mul,d2,d4,
   ←show f.coeff 1=(h.coeff 0).derivative from fe 0,←show f.coeff 3=(h.coeff 2).derivative from fe 1,←show f.coeff 5=(h.coeff 4).derivative from fe 2]
  ring
 have e:h.eval P*P.derivative+h.eval Q*Q.derivative=f.eval P+f.eval Q:=by rw[pg,qg]
 rw[he,he,eval_eq_sum_range' (n:=6) (by omega),eval_eq_sum_range' (n:=6) (by omega)] at e
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
 rw[derivative_mul,hp,he,derivative_add]
 unfold U
 rw[CharTwo.add_sq]
 have zz:(2:L[X])=0:=CharTwo.two_eq_zero
 linear_combination e+(f.coeff 0+f.coeff 1*(Q+P)+f.coeff 3*P^3+f.coeff 5*P^5-(f.coeff 4+f.coeff 5*Q)*P^2*Q^2-
  (h.coeff 2*Q^2+h.coeff 4*Q^4+h.coeff 4*P^2*Q^2)*Q.derivative)*zz
end
section
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
noncomputable def weight (d:Deck L) (k:List L):ℕ:=if k∈d.keys then d.wt k else 0
theorem key60 {d:Deck L} {y z:L} {m lc:ℕ} (l:0<lc) (P:L[X]) (py:P.eval 0=y) (pz:P.coeff 1=z)
  (raw:d.reward P=lc*m) (big:4≤m) (a:weight d [y]=2*lc) (b:weight d [y,z]=2*lc)
  (wf:∀k:List L,k.head?=some y→weight d k=0∨weight d k=lc∨weight d k=2*lc):
  ∃c:List L,3≤c.length∧weight d c≤lc∧(∀Q:L[X],keyMatches c Q→Q.coeff 1=z)∧∀Q:L[X],(X:L[X])^(m-1)∣Q-P→keyMatches c Q:=by
 let k (j:ℕ):=List.ofFn (fun i:Fin (j+1)=>P.coeff i.val)
 have size (j:ℕ):(k j).length=j+1:=by simp[k]
 have fit (j:ℕ):keyMatches (k j) P:=by
  intro i
  exact (List.get_ofFn (fun i:Fin (j+1)=>P.coeff i.val) i).symm
 have one (j:ℕ):(k j).head?=some y:=by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py]
 suffices ∃j∈Finset.range (m-1),weight d (k j)≤lc by
  obtain ⟨j,hj,lj⟩:=this
  have hi:2≤j:=by
   by_contra! t
   interval_cases j
   ·rw[show k 0=[y] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py],a] at lj;omega
   ·rw[show k 1=[y,z] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py,pz],b] at lj;omega
  refine ⟨k j,by rw[size];omega,lj,?_,?_⟩
  ·intro Q hq
   let i:Fin (k j).length:=⟨1,by rw[size];omega⟩
   exact (hq i).trans (((fit j i).symm).trans pz)
  intro Q hQ i
  have lt:=Finset.mem_range.mp hj
  have le:=i.isLt
  have jl:=size j
  have c:=X_pow_dvd_iff.mp hQ i.val (by omega)
  rw[coeff_sub,sub_eq_zero] at c
  exact c.trans (fit j i)
 by_contra! no
 have e (j:ℕ) (hj:j∈Finset.range (m-1)):weight d (k j)=2*lc:=by
  have t:=no j hj
  have v:=wf _ (one j)
  omega
 have sub:(Finset.range (m-1)).image k⊆d.keys:=by
  intro q hq
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  by_contra nn
  have t:=no j hj
  simp[weight,nn] at t
 have inj:Function.Injective k:=by
  intro i j h
  have u:=congrArg List.length h
  simpa only [size,Nat.add_right_cancel_iff] using u
 have lim:=(Finset.sum_le_sum_of_subset (f:=fun q=>if keyMatches q P then d.wt q else 0) sub)
 rw[Finset.sum_image inj.injOn] at lim
 change (∑j∈Finset.range (m-1),if keyMatches (k j) P then d.wt (k j) else 0)≤d.reward P at lim
 have eq (j:ℕ) (hj:j∈Finset.range (m-1)):(if keyMatches (k j) P then d.wt (k j) else 0)=2*lc:=by
  rw[if_pos (fit j),←e j hj,weight,if_pos (sub (Finset.mem_image_of_mem k hj))]
 rw[Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,smul_eq_mul,raw] at lim
 have x:=Nat.mul_lt_mul_of_pos_right (show m<(m-1)*2 by omega) l
 rw[Nat.mul_assoc,Nat.mul_comm m] at x
 exact x.not_ge lim
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Tip52
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
namespace Tip52
private theorem cm0 (a b:L[X]): (a*b).coeff 0=a.coeff 0*b.coeff 0:=by
 simp[coeff_zero_eq_eval_zero]
private theorem cm1 (a b:L[X]): (a*b).coeff 1=a.coeff 0*b.coeff 1+a.coeff 1*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm2 (a b:L[X]): (a*b).coeff 2 =
  a.coeff 0*b.coeff 2+a.coeff 1*b.coeff 1+a.coeff 2*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm3 (a b:L[X]): (a*b).coeff 3 =
  a.coeff 0*b.coeff 3+a.coeff 1*b.coeff 2+a.coeff 2*b.coeff 1+a.coeff 3*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm4 (a b:L[X]): (a*b).coeff 4 =
  a.coeff 0*b.coeff 4+a.coeff 1*b.coeff 3+a.coeff 2*b.coeff 2+a.coeff 3*b.coeff 1+a.coeff 4*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem coeffs (p:BiPoly L) (P:L[X]) (pn:p.natDegree≤5)
  (ord:OrdinaryOrder p 2) (p11:(p.coeff 1).coeff 1=0) (p13:(p.coeff 1).coeff 3=0)
  (p31:(p.coeff 3).coeff 1=0) (hz:P.coeff 0=0):
  (p.eval P).coeff 0=0∧(p.eval P).coeff 1=0 ∧
  (p.eval P).coeff 2=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*(P.coeff 1)^2 ∧
  (p.eval P).coeff 3=(p.coeff 0).coeff 3+(p.coeff 1).coeff 2*P.coeff 1+
   (p.coeff 2).coeff 1*(P.coeff 1)^2+(p.coeff 3).coeff 0*(P.coeff 1)^3 ∧
  (p.eval P).coeff 4=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*(P.coeff 1)^2+
   (p.coeff 4).coeff 0*(P.coeff 1)^4+(p.coeff 2).coeff 0*(P.coeff 2)^2+
   ((p.coeff 1).coeff 2+(p.coeff 3).coeff 0*(P.coeff 1)^2)*P.coeff 2:=by
 have p00:=ord 0 0 (by decide)
 have p10:=ord 1 0 (by decide)
 have p01:=ord 0 1 (by decide)
 have pp: (P*P).coeff 3=0:=by
  rw[cm3,hz,zero_mul,mul_zero,add_zero,mul_comm (P.coeff 2),zero_add,CharTwo.add_self_eq_zero]
 have sq:(P*P).coeff 4=(P.coeff 2)^2:=by
  rw[cm4,hz,zero_mul,mul_zero,zero_add,add_zero,mul_comm (P.coeff 3),add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,pow_two]
 rw[eval_eq_sum_range' (n:=6) (by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_succ,pow_zero,one_mul,mul_one,
  coeff_add,pp,sq,cm2,cm3,cm4,cm0,cm1,hz,p00,p01,p10,p11,p13,p31,
  zero_mul,mul_zero,add_zero,zero_add]
 ring_nf
 simp
private def leading (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*z^2
private def side (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*z^2+(p.coeff 4).coeff 0*z^4
private theorem contact (p q:BiPoly L) (pn:p.natDegree≤5) (qn:q.natDegree≤5)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (hodd:∀j:ℕ,j%2=1→q.coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→(p.coeff b).coeff a=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative)
  (P:L[X]) (hz:P.coeff 0=0) (g:p.eval P=q.eval P*P.derivative):
  leading p (P.coeff 1)=leading q (P.coeff 1)*P.coeff 1 ∧
  (q.eval P).coeff 2=leading q (P.coeff 1) ∧
  ((q.eval P).coeff 2=0→(q.eval P).coeff 3=0→
   side p (P.coeff 1)+(p.coeff 2).coeff 0*(P.coeff 2)^2=
   (side q (P.coeff 1)+(q.coeff 2).coeff 0*(P.coeff 2)^2)*P.coeff 1):=by
 obtain ⟨_,_,f2,_,f4⟩:=coeffs p P pn fo (fodd 1 1 rfl rfl) (fodd 3 1 rfl rfl) (fodd 1 3 rfl rfl) hz
 have h1:=hodd 1 rfl
 have h3:=hodd 3 rfl
 obtain ⟨a,b,h2,hc,h4⟩:=coeffs q P qn ho (by rw[h1,coeff_zero]) (by rw[h1,coeff_zero])
  (by rw[h3,coeff_zero]) hz
 have der:P.derivative.coeff 0=P.coeff 1:=by simp[coeff_derivative]
 refine ⟨?_,h2,?_⟩
 ·change _=leading q (P.coeff 1)*_
  unfold leading
  rw[←f2,g,cm2,a,b,der,h2,zero_mul,zero_mul,zero_add,zero_add]
 intro c d
 have f12:(p.coeff 1).coeff 2=(q.coeff 0).coeff 3:=by
  rw[show p.coeff 1=(q.coeff 0).derivative from fe 0,coeff_derivative]
  simp[CharTwo.two_eq_zero]
 have f30:(p.coeff 3).coeff 0=(q.coeff 2).coeff 1:=by
  rw[show p.coeff 3=(q.coeff 2).derivative from fe 1,coeff_derivative]
  simp
 rw[h1,h3] at hc h4
 simp only[coeff_zero,zero_mul,add_zero] at hc h4
 rw[f12,f30,←hc,d,zero_mul,add_zero] at f4
 unfold side
 rw[←f4,←h4,g,cm4,a,b,c,d,der]
 simp
private theorem sqinj {z w:L} (e:z^2=w^2):z=w:=by
 have t:(z-w)^2=0:=by
  rw[sub_sq,e,show (2:L)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (by by_contra n;exact pow_ne_zero 2 n t)
private theorem stiff (p q:BiPoly L)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (ex:¬OrdinaryOrder p 3∨¬OrdinaryOrder q 3)
  (f11:(p.coeff 1).coeff 1=0) (h11:(q.coeff 1).coeff 1=0)
  {z w:L} (ne:z≠w) (h:leading q z=0) (f:leading p z=leading q z*z)
  (g:leading p w=leading q w*w):
  leading q w≠0∧(p.coeff 2).coeff 0≠(q.coeff 2).coeff 0*z:=by
 rw[h,zero_mul] at f
 have zz:w^2-z^2≠0:=sub_ne_zero.mpr (fun e=>ne (sqinj e.symm))
 have step (a:BiPoly L) (a0:leading a z=0):leading a w=(a.coeff 2).coeff 0*(w^2-z^2):=by
  unfold leading at *
  linear_combination a0
 have next (a:BiPoly L) (o:OrdinaryOrder a 2) (one:(a.coeff 1).coeff 1=0)
   (az:leading a z=0) (aw:leading a w=0):OrdinaryOrder a 3:=by
  have v:(a.coeff 2).coeff 0=0:=by
   rw[step a az] at aw
   exact (mul_eq_zero.mp aw).resolve_right zz
  unfold leading at az
  rw[v,zero_mul,add_zero] at az
  intro i j ij
  by_cases lo:i+j<2
  ·exact o i j lo
  rcases (show (i=0∧j=2)∨(i=1∧j=1)∨(i=2∧j=0) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption
 have n:leading q w≠0:=by
  intro m
  rw[m,zero_mul] at g
  exact ex.elim (fun v=>v (next p fo f11 f g)) (fun v=>v (next q ho h11 h m))
 refine ⟨n,?_⟩
 intro a
 have d:leading q w*z=leading q w*w:=by
  rw[←g,step p f,step q h,a]
  ring
 exact ne (mul_left_cancel₀ n d)
theorem stiff_shift (f h:BiPoly L) (x y:L) (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3∨¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1→(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  {P W:L[X]} (p0:(taylor x P).eval 0=y) (w0:(taylor x W).eval 0=y)
  (pg:f.eval P=h.eval P*P.derivative) (wg:f.eval W=h.eval W*W.derivative)
  (ne:(taylor x P).coeff 1≠(taylor x W).coeff 1)
  (p2:(taylor x (h.eval P)).coeff 2=0):
  (taylor x (h.eval W)).coeff 2≠0 ∧
  ((shiftBi x y f).coeff 2).coeff 0≠((shiftBi x y h).coeff 2).coeff 0*(taylor x P).coeff 1:=by
 let a:=shiftBi x y f
 let b:=shiftBi x y h
 have contact' (R:L[X]) (r0:(taylor x R).eval 0=y) (rg:f.eval R=h.eval R*R.derivative):
   leading a ((taylor x R).coeff 1)=leading b ((taylor x R).coeff 1)*(taylor x R).coeff 1 ∧
   (taylor x (h.eval R)).coeff 2=leading b ((taylor x R).coeff 1) ∧
   ((taylor x (h.eval R)).coeff 2=0→(taylor x (h.eval R)).coeff 3=0→
    side a ((taylor x R).coeff 1)+(a.coeff 2).coeff 0*((taylor x R).coeff 2)^2=
    (side b ((taylor x R).coeff 1)+(b.coeff 2).coeff 0*((taylor x R).coeff 2)^2)*(taylor x R).coeff 1):=by
  have c:=contact a b ((shift_degree f x y).le.trans fc)
   ((shift_degree h x y).le.trans (by omega)) fo ho hodd fodd fe (taylor x R-C y)
   (by rw[coeff_zero_eq_eval_zero,eval_sub,r0,eval_C,sub_self]) (by
    unfold a b
    rw[shifted_eval,shifted_eval,rg,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero])
  unfold b at c
  rw[shifted_eval] at c
  simpa only [coeff_sub,coeff_C,ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_right (show (2:ℕ)≠0 by decide),sub_zero] using c
 obtain ⟨pf,ph,pd⟩:=contact' P p0 pg
 obtain ⟨wf,wh,_⟩:=contact' W w0 wg
 obtain ⟨n,c⟩:=stiff a b fo ho ex (fodd 1 1 rfl rfl) (by unfold b;rw[hodd 1 rfl,coeff_zero])
  ne (ph.symm.trans p2) pf wf
 exact ⟨wh ▸ n,c⟩
private theorem take (d:Deck L) (e:Deck L):
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,weight d k*e.wt k):=by
 rw[Deck.overlay_cost]
 simp only[weight,ite_mul,zero_mul]
theorem base_reward (d:Deck L) {y z:L} {P:L[X]} (py:P.eval 0=y) (pz:P.coeff 1=z):
  weight d [y]+weight d [y,z]≤d.reward P:=by
 have h:keyMatches [y] P:=by simp[keyMatches,coeff_zero_eq_eval_zero,py]
 have g:keyMatches [y,z] P:=by
  rw[matches_cons]
  simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
  simp[py,pz]
 let U:Finset (List L):={[y],[y,z]}
 have sub:U.filter (·∈d.keys) ⊆ d.keys:=fun _ t=>(Finset.mem_filter.mp t).2
 unfold Deck.reward
 refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
 rw[Finset.sum_filter]
 unfold U
 rw[Finset.sum_insert (by simp),Finset.sum_singleton]
 simp[h,g,weight]
private theorem two (P:L[X]) (y z:L):keyMatches [y,z] P↔P.eval 0=y∧P.coeff 1=z:=by
 rw[matches_cons]
 simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
  sectionTail_coeff,zero_add]
 simp[eq_comm]
private theorem one (P:L[X]) (y:L):keyMatches [y] P↔P.eval 0=y:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]
private noncomputable def twin (y w:L) (c:List L) (len:2≤c.length):Deck L where
 keys:={[y],c,[y,w]}
 wt:=fun k=>if k=[y] then 27000 else 13500
 pos:=by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl|rfl
  ·simp
  ·intro h;simp[h] at len
  ·simp
 unit:=by intro k _;split<;>exact ⟨by decide,by decide⟩
theorem branch (f h:BiPoly L) (x y:L) (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3∨¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1→(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  (V:Finset L) (size:V.card=2) (d:Deck L)
  (weight_eq:∀k:List L,k.head?=some y→ weight d k=0∨weight d k=10000∨weight d k=20000)
  (F:L[X]→Prop)
  (graph:∀P,F P→ h.eval P≠0∧f.eval P=h.eval P*P.derivative)
  (raw:∀P,F P→ d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P))
  (full:∀z∈V,∃P,F P∧(taylor x P).eval 0=y∧(taylor x P).coeff 1=z)
  (hit:∀P,F P→(taylor x P).eval 0=y→(taylor x P).coeff 1∈V):
  ∃e:Deck L,e.cost≤d.cost+2450250000∧[y]∈e.keys∧20250≤e.wt [y]∧∀P,F P→
   d.reward (taylor x P)+(if (taylor x P).eval 0=y then 40500 else 0)≤e.reward (taylor x P) ∧
   e.count (taylor x P)≤d.count (taylor x P)+2:=by
 have lo:=weight_eq [y] rfl
 have v (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y) {z:L} (pz:(taylor x P).coeff 1=z)
   (i:ℕ) (budget:10000*i<weight d [y]+weight d [y,z]):(taylor x (h.eval P)).coeff i=0:=by
  have a:=base_reward d py pz
  rw[raw P hp] at a
  have ne:= (graph P hp).1
  have lb:i+1≤rootMultiplicity x (h.eval P):=by omega
  have b:=(le_rootMultiplicity_iff ne).mp lb
  obtain ⟨c,e⟩:=b
  apply X_pow_dvd_iff.mp _ _ (show i < i+1 by omega)
  rw[e,taylor_mul,taylor_pow]
  simp[taylor_apply,add_comm]
 obtain ⟨z,w,ne,eq,larger⟩:∃z w:L,z≠w∧V={z,w}∧weight d [y,w]≤weight d [y,z]:=by
  obtain ⟨z,w,ne,eq⟩:=Finset.card_eq_two.mp size
  rcases le_total (weight d [y,w]) (weight d [y,z]) with a|a
  ·exact ⟨z,w,ne,eq,a⟩
  ·exact ⟨w,z,ne.symm,eq.trans (Finset.pair_comm z w),a⟩
 have zc:=weight_eq [y,z] rfl
 have wc:=weight_eq [y,w] rfl
 obtain ⟨c,len,neq,cap,atZ,onZ⟩:∃c:List L,2≤c.length∧c≠[y,w]∧
   2*weight d [y]+weight d c+weight d [y,w]≤50000∧
   (∀Q:L[X],keyMatches c Q→Q.coeff 1=z)∧
   ∀Q,F Q→(taylor x Q).eval 0=y→(taylor x Q).coeff 1=z→keyMatches c (taylor x Q):=by
  by_cases easy:2*weight d [y]+weight d [y,z]+weight d [y,w]≤50000
  ·exact ⟨[y,z],le_rfl,by simp[ne],easy,fun Q h=>((two _ _ _).mp h).2,fun Q _ hy hz=>(two _ _ _).mpr ⟨hy,hz⟩⟩
  obtain ⟨P,hp,py,pz⟩:=full z (by simp[eq])
  obtain ⟨W,hw,wy,wz⟩:=full w (by simp[eq])
  have n:(taylor x P).coeff 1≠(taylor x W).coeff 1:=by rwa [pz,wz]
  obtain ⟨r,u⟩:=stiff_shift f h x y fc hc fo ho ex hodd fodd fe py wy (graph P hp).2
   (graph W hw).2 n (v P hp py pz 2 (by omega))
  have h0:weight d [y]=20000∧weight d [y,z]=20000∧weight d [y,w]=0:=by
   have hw0:weight d [y]+weight d [y,w]≤20000:=by
    by_contra! hg
    exact r (v W hw wy wz 2 (by omega))
   omega
  have br:=base_reward d py pz
  rw[raw P hp] at br
  obtain ⟨c,len,cost,atZ,common⟩:=key60 (lc:=10000) (by decide) _ py pz (raw P hp) (by omega) h0.1 h0.2.1 weight_eq
  have neq:c≠[y,w]:=by intro a;rw[a] at len;simp at len
  refine ⟨c,by omega,neq,by omega,atZ,?_⟩
  intro Q hq qy qz
  apply common
  have conv (S:L[X]) (hs:F S):(shiftBi x y f).eval (taylor x S-C y)=(shiftBi x y h).eval (taylor x S-C y)*(taylor x S-C y).derivative:=by
   rw[shifted_eval,shifted_eval,(graph S hs).2,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  rw[←sub_sub_sub_cancel_right (taylor x Q) (taylor x P) (C y)]
  apply meet60 _ _ ((shift_degree f x y).le.trans fc) ((shift_degree h x y).le.trans (by omega))
   hodd fe _ _ (conv P hp) (conv Q hq)
  ·simp[py]
  ·simp[qy]
  ·simpa [coeff_sub,pz,qz] using u
  ·rw[shifted_eval,taylor_power_dvd]
   exact (le_rootMultiplicity_iff (graph P hp).1).mp le_rfl
 have a:c≠[y]:=by intro e;rw[e] at len;simp at len
 refine ⟨d.overlay (twin y w c len),?_,Finset.mem_union.mpr (Or.inr (by simp[twin])),?_,?_⟩
 ·rw[take]
  unfold Deck.cost
  simp[twin,a,Ne.symm a,neq]
  omega
 ·simp only[Deck.overlay,twin,Finset.mem_insert,Finset.mem_singleton,true_or,↓reduceIte]
  omega
 intro P hp
 have choose:(taylor x P).eval 0=y→(taylor x P).coeff 1=z∨(taylor x P).coeff 1=w:=by
  intro h
  simpa [eq] using hit P hp h
 constructor
 ·rw[Deck.overlay_reward]
  apply Nat.add_le_add_left
  unfold Deck.reward
  by_cases h:(taylor x P).eval 0=y
  ·rcases choose h with r|r
   ·simp[twin,a,Ne.symm a,neq,h,one,two,onZ P hp h r];omega
   ·simp[twin,a,Ne.symm a,neq,h,one,two,r];omega
  ·simp[h]
 refine (Deck.overlay_count _ _ _).trans (Nat.add_le_add_left ?_ _)
 change (∑k∈({[y],c,[y,w]}:Finset (List L)),if keyMatches k (taylor x P) then 1 else 0)≤_
 rw[Finset.sum_insert (by simp[Ne.symm a]),Finset.sum_insert (by simp[neq]),Finset.sum_singleton]
 by_cases h:keyMatches c (taylor x P)
 ·have r:=(atZ _ h).trans_ne ne
  rw[if_pos h,if_neg (fun v=>r ((two _ _ _).mp v).2)]
  split<;>decide
 ·rw[if_neg h]
  split_ifs<;>decide
end Tip52
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
end Batch68TipBranch60

section Batch68FourthJetMint49
set_option linter.all false

section UnitFourthFactors49
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial
local notation (priority := high) "X" => Polynomial.X
abbrev Ext (L:Type) [Field L]:=AlgebraicClosure (FractionRing L[X])
def emb (L:Type) [Field L]:L[X] →+* Ext L:=
 (algebraMap (FractionRing L[X]) (Ext L)).comp (algebraMap L[X] (FractionRing L[X]))
structure Measure (L:Type) [Field L] where
 val:Ext L→ℝ
 prod: ∀ {u v:Ext L},u≠0→v≠0→val (u*v)=val u+val v
 add: ∀ {u v:Ext L} {s:ℝ},(u=0∨s≤val u)→(v=0∨s≤val v) →
  (u+v=0∨s≤val (u+v))
 pol: ∀ {p:L[X]},p≠0→val (emb L p)=(p.rootMultiplicity 0:ℝ)
private theorem emb_inj (L:Type) [Field L]:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
private theorem valuation_of_X (L:Type) [Field L]:
  ∃ B:ValuationSubring (Ext L),B.valuation (emb L X)<1 ∧
   ∀ p:L[X],B.valuation (emb L p)≤1:=by
 let f:=(emb L).rangeRestrict
 have hn: ¬ IsUnit (f X):=by
  intro h
  obtain ⟨y,hy⟩:=isUnit_iff_exists_inv.mp h
  obtain ⟨p,rfl⟩:=(emb L).rangeRestrict_surjective y
  apply not_isUnit_X (R:=L)
  refine isUnit_iff_exists_inv.mpr ⟨p,emb_inj L ?_⟩
  rw[map_mul,map_one]
  exact congrArg Subtype.val hy
 let I:=Ideal.span ({f X}:Set (emb L).range)
 obtain ⟨B,hA,hB⟩:=I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top hn)
 refine ⟨B,(B.mem_nonunits_iff).mp (hB ⟨f X,Ideal.subset_span (by simp),rfl⟩), ?_⟩
 exact fun p=> (B.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩)
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem valuation_of_poly (h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)≤1) (p:L[X]) (hp:p≠0):
  v (emb L p)=v (emb L X)^p.rootMultiplicity 0:=by
 obtain ⟨q,e,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
 rw[map_zero,sub_zero] at e nd
 have hn:q.coeff 0≠0:=mt X_dvd_iff.mpr nd
 have hc:v (emb L (C (q.coeff 0)))=1:=by
  refine le_antisymm (bd _) ?_
  have f:=mul_le_mul_of_nonneg_left (bd (C (q.coeff 0)⁻¹))
   (show 0≤v (emb L (C (q.coeff 0))) from zero_le)
  rw[← map_mul,← map_mul,← map_mul,mul_inv_cancel₀ hn,
   map_one,map_one,map_one,mul_one] at f
  exact f
 have hq:v (emb L q)=1:=by
  apply Eq.trans _ hc
  apply v.map_eq_of_sub_lt
  rw[hc,← map_sub]
  obtain ⟨r,hr⟩:=X_dvd_sub_C (p:=q)
  rw[hr,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bd r)) h
 calc
  v (emb L p)
  _=v (emb L (X^(p.rootMultiplicity 0)*q)):=congrArg (fun p=> v (emb L p)) e
  _=_:=by rw[map_mul,map_pow,map_mul,map_pow,hq,mul_one]
end
private def Represents {Γ:Type*} [LinearOrderedCommGroupWithZero Γ] (g u:Γ) (r:ℝ):Prop:=
 ∃ (m:ℕ) (z:ℤ),0 < m∧u^m=g^z∧r*m=z
section
variable {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v:Γ} {r s:ℝ}
private theorem Represents.compare (hg:0<g) (ht:g<1)
  (hu:Represents g u r) (hv:Represents g v s) (h:u≤v):s≤r:=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 have hp:g^(z*n)≤g^(w*m):=by
  rw[zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← hu,← hv,
   ← pow_mul,← pow_mul,Nat.mul_comm n m]
  exact pow_le_pow_left₀ zero_le h _
 have hz:(w:ℝ)*m≤(z:ℝ)*n:=by
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ hg ht).mp hp
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < m*(n:ℝ) by positivity)
 rw[← hs,← hr] at hz
 linarith
private theorem Represents.product (hg:0<g)
  (hu:Represents g u r) (hv:Represents g v s):Represents g (u*v) (r+s):=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 refine ⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
 ·rw[mul_pow,zpow_add₀ hg.ne',zpow_mul,zpow_mul,zpow_natCast,
   zpow_natCast,← hu,← hv,← pow_mul,← pow_mul,Nat.mul_comm n m]
 ·push_cast
  rw[← hr,← hs]
  ring
end
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem valuation_fraction (h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)≤1) (u:Ext L) (hu:u≠0):
  ∃ r:ℝ,Represents (v (emb L X)) (v u) r:=by
 obtain ⟨m,t,hm,_,hv⟩:=v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
  (Algebra.IsAlgebraic.isAlgebraic (R:=FractionRing L[X]) u)
 obtain ⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective L[X] t
 have pq:p≠0:=by
  rintro rfl
  simp only[map_zero,zero_div] at hv
  exact (pow_ne_zero m ((v.ne_zero_iff).mpr hu)) hv
 have qq:q≠0:=nonZeroDivisors.ne_zero hq
 let z:ℤ:=(p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0
 refine ⟨(z:ℝ)/m,m,z,hm, ?_,div_mul_cancel₀ _ (by positivity)⟩
 rw[hv,map_div₀,map_div₀]
 change v (emb L p)/v (emb L q)=_^((p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0)
 rw[zpow_sub₀,zpow_natCast,zpow_natCast,valuation_of_poly v h bd p pq,
  valuation_of_poly v h bd q qq]
 apply (v.ne_zero_iff).mpr
 intro hx
 exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
end
theorem measure_exists (L:Type) [Field L] [CharP L 2]:Nonempty (Measure L):=by
 classical
 obtain ⟨B,h,bd⟩:=valuation_of_X L
 let v:=B.valuation
 let g:=v (emb L X)
 have hg:0<g:=by
  refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_)
  intro hx
  exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
 have spec: ∀ u:Ext L,∃ r:ℝ,u≠0→Represents g (v u) r:=by
  intro u
  by_cases hn:u≠0
  ·obtain ⟨r,hr⟩:=valuation_fraction v h bd u hn
   exact ⟨r,fun _=> hr⟩
  ·exact ⟨0,fun h=> False.elim (hn h)⟩
 choose ord ho using spec
 have uniq {u:Ext L} {a:ℝ} (hu:u≠0) (ha:Represents g (v u) a):ord u=a:=
  le_antisymm (Represents.compare hg h ha (ho u hu) le_rfl)
   (Represents.compare hg h (ho u hu) ha le_rfl)
 refine ⟨⟨ord, ?_, ?_, ?_⟩⟩
 ·intro u z hu hz
  refine uniq (mul_ne_zero hu hz) ?_
  rw[map_mul]
  exact Represents.product hg (ho u hu) (ho z hz)
 ·intro u z s hu hz
  rcases hu with rfl | hu
  ·simpa only [zero_add] using hz
  rcases hz with rfl | hz
  ·simp only[add_zero]
   exact Or.inr hu
  by_cases hz0:z=0
  ·rw[hz0,add_zero]
   exact Or.inr hu
  by_cases hu0:u=0
  ·rw[hu0,zero_add]
   exact Or.inr hz
  by_cases he:u+z=0
  ·exact Or.inl he
  right
  rcases v.map_add' u z with hw|hw
  ·exact le_trans hu (Represents.compare hg h (ho _ he) (ho _ hu0) hw)
  ·exact le_trans hz (Represents.compare hg h (ho _ he) (ho _ hz0) hw)
 ·intro p hp
  apply uniq
  ·intro he
   exact hp (emb_inj L (he.trans (map_zero _).symm))
  refine ⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
  ·rw[pow_one,zpow_natCast]
   exact valuation_of_poly v h bd p hp
  ·simp
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
structure Curve (L:Type) [Field L] where
 a:L[X]
 b:L[X]
 c:L[X]
 u:L[X]
 v:L[X]
 w:L[X]
namespace Curve
variable (g:Curve L)
def h:BiPoly L:=C g.a*X^4+C g.b*X^2+C g.c
def f:BiPoly L:=C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
 C g.v*X^2+C g.c.derivative*X+C g.w
def E (p:L[X]):=g.u+(g.a*p).derivative
def D (p:L[X]):=g.v+(g.b*p).derivative
theorem h_add (p z:L[X]):
  g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2:=by
 simp only[h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq]
 rw[show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2];ring
theorem h_eval (p:L[X]):g.h.eval p=g.a*p^4+g.b*p^2+g.c:=by simp[h]
theorem f_eval (p:L[X]):g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
  g.v*p^2+g.c.derivative*p+g.w:=by simp[f]
theorem f_shift (p z:L[X]) (eq:g.f.eval p=g.h.eval p*p.derivative):
  g.f.eval (p+z)+g.h.eval (p+z)*p.derivative =
  (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5:=by
 have two:(p+z)^2=p^2+z^2:=CharTwo.add_sq p z
 have four:(p+z)^4=p^4+z^4:=by
  rw[show 4=2*2 by decide,pow_mul,two,CharTwo.add_sq,←pow_mul,←pow_mul]
 have third:(p+z)^3=(p^2+z^2)*(p+z):=by rw[←two];ring
 have fifth:(p+z)^5=(p^4+z^4)*(p+z):=by rw[←four];ring
 have pp:(p^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have p4:(p^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul];simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have h0:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[eq,CharTwo.add_self_eq_zero]
 rw[g.h_add,g.f_eval,fifth,four,third,two]
 rw[g.f_eval,g.h_eval] at h0
 simp only[g.h_eval,derivative_add,derivative_mul,p4,pp,D,E]
 linear_combination h0
structure Sect (B:ℕ) where
 P:L[X]
 good:g.h.eval P≠0
 eq:g.f.eval P=g.h.eval P*P.derivative
 cap:rootMultiplicity 0 (g.h.eval P)≤ B
end Curve
def ordB (B:ℕ) (p:L[X]):ℕ:=if p=0 then B else rootMultiplicity 0 p
def cut (p:L[X]) (k:ℕ):=(X:L[X])^k∣p
theorem cut_ord {p:L[X]} {n:ℕ} (pn:p≠0):cut p n↔n≤ rootMultiplicity 0 p:=by
 rw[le_rootMultiplicity_iff pn,C_0,sub_zero];rfl
theorem cut.toOrd {p:L[X]} {n B:ℕ} (h:cut p n) (le:n≤ B):n≤ ordB B p:=by
 unfold ordB
 split_ifs with z
 ·exact le
 exact (cut_ord z).mp h
theorem cut.down {p:L[X]} {n m:ℕ} (h:cut p n) (le:m≤ n):cut p m:=
 dvd_trans (pow_dvd_pow _ le) h
theorem cutB (p:L[X]) (B:ℕ):cut p (ordB B p):=by
 unfold ordB;split_ifs with z
 ·rw[z];exact dvd_zero _
 exact (cut_ord z).mpr le_rfl
theorem cut.mul {p q:L[X]} {n m:ℕ} (h:cut p n) (k:cut q m):cut (p*q) (n+m):=by
 unfold cut;rw[pow_add];exact mul_dvd_mul h k
theorem cut.pow {p:L[X]} {n:ℕ} (h:cut p n) (m:ℕ):cut (p^m) (m*n):=by
 unfold cut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h m
theorem cut.add {p q:L[X]} {n:ℕ} (h:cut p n) (k:cut q n):cut (p+q) n:=dvd_add h k
theorem cut.deriv {p:L[X]} {n:ℕ} (h:cut p n):cut p.derivative (n-1):=by
 obtain ⟨q,rfl⟩:=h
 rw[derivative_mul,derivative_X_pow]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
end
section
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ}
namespace Sect
section
def r (s:g.Sect B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a (g:Curve L) (B:ℕ):ℕ:=ordB B g.a
def b (g:Curve L) (B:ℕ):ℕ:=ordB B g.b
def d (s:g.Sect B):ℕ:=ordB B (g.D s.P)
def e (s:g.Sect B):ℕ:=ordB B (g.E s.P)
def M (s:g.Sect B) (j:ℕ):ℕ:=if j=0 then 0 else
 min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m (s:g.Sect B) (j:ℕ):ℕ:=s.M (j+1)-s.M j
variable (s:g.Sect B)
@[simp] theorem zero:s.M 0=0:=by simp[M]
theorem rc:s.r≤ B:=s.cap
theorem leR (j:ℕ):s.M j≤ s.r:=by unfold M;split_ifs<;>omega
theorem ca (j:ℕ):s.M j≤ a g B+4*j:=by unfold M;split_ifs<;>omega
theorem cb (j:ℕ):s.M j≤ b g B+2*j:=by unfold M;split_ifs<;>omega
theorem ce (j:ℕ):s.M j≤ s.e+3*j+1:=by unfold M;split_ifs<;>omega
theorem cd (j:ℕ):s.M j≤ s.d+j+1:=by unfold M;split_ifs<;>omega
theorem mono (j:ℕ):s.M j≤ s.M (j+1):=by
 simp only[M,Nat.succ_ne_zero,ite_false]
 split<;>omega
theorem step (j:ℕ):s.M j+s.m j=s.M (j+1):=Nat.add_sub_of_le (s.mono j)
theorem full:s.M B=s.r:=by
 have:=s.rc;unfold M;split_ifs<;>omega
theorem conc (j:ℕ) (jp:0< j):s.m j≤ s.m (j-1):=by
 have h:=s.step j
 have h':=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at h'
 have r:=s.leR (j-1)
 have a:=s.ca (j-1)
 have b:=s.cb (j-1)
 have e:=s.ce (j-1)
 have d:=s.cd (j-1)
 have r':=s.leR (j+1)
 have a':=s.ca (j+1)
 have b':=s.cb (j+1)
 have e':=s.ce (j+1)
 have d':=s.cd (j+1)
 have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=ite_eq_right (by omega)
 omega
theorem cutR:cut (g.h.eval s.P) s.r:=(cut_ord s.good).mpr le_rfl
theorem same_le (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j):s.M j≤ t.M j:=by
 by_cases z:j=0
 ·simp[z]
 have aa:=s.ca j
 have bb:=s.cb j
 have rr:=s.leR j
 have top:=s.rc
 have dp:=s.cd j
 have ep:=s.ce j
 have a0:cut g.a (a g B):=cutB _ _
 have b0:cut g.b (b g B):=cutB _ _
 have T:=s.cutR.down rr
 have R:=((T.add ((a0.mul (share.pow 4)).down aa)).add ((b0.mul (share.pow 2)).down bb))
 rw[←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at R
 have R0:s.M j≤ t.r:=(cut_ord t.good).mp R
 have E:cut (g.E s.P+g.E t.P) (a g B+j-1):=by
  convert (a0.mul share).deriv using 1
  unfold E;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
 have D:cut (g.D s.P+g.D t.P) (b g B+j-1):=by
  convert (b0.mul share).deriv using 1
  unfold D;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
 have EE:=((cutB _ B).down (show s.M j-(3*j+1)≤ s.e by omega)).add (E.down (by omega))
 have DD:=((cutB _ B).down (show s.M j-(j+1)≤ s.d by omega)).add (D.down (by omega))
 rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add] at EE DD
 have E0:s.M j-(3*j+1)≤ t.e:=EE.toOrd (by omega)
 have D0:s.M j-(j+1)≤ t.d:=DD.toOrd (by omega)
 conv_rhs=> unfold M;rw[ite_eq_right z]
 omega
theorem same (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j):s.M j=t.M j:=
 le_antisymm (s.same_le t j share) (t.same_le s j (by rwa[add_comm]))
end
section
variable (s:g.Sect B)
theorem shift_h:
  g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.h_add]
theorem shift_f:
  g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
   C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
   C (g.E s.P)*X^4+C g.a.derivative*X^5:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow]
 exact g.f_shift s.P z s.eq
private theorem residue_eq (p:BiPoly L) (y:L[X]):
  residue (p.comp (C y+X))=taylor (y.eval 0) (residue p):=by
 simp only[residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  coe_evalRingHom,taylor_apply,add_comm]
private theorem at_zero {p:L[X]} {n j r:ℕ} (h:cut p n) (le:r≤ n+j):
  (X:L[X])^r∣C (p.eval 0)*X^j:=by
 by_cases z:r≤ j
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
 have q:cut p 1:=h.down (by omega)
 have e:p.eval 0=0:=by
  obtain ⟨a,h⟩:=q
  rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
 simp[e]
theorem first_h:(X-C (s.P.eval 0))^s.m 0∣residue g.h:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1
 have h0:s.m 0=s.M 1:=by simp[m]
 rw[h0,←taylor_power_dvd,←residue_eq,s.shift_h]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 refine dvd_add (dvd_add ?_ (at_zero (cutB _ B) (by change s.M 1≤ a g B+4;omega)))
  (at_zero (cutB _ B) (by change s.M 1≤ b g B+2;omega))
 simpa using at_zero (j:=0) s.cutR (by simpa using r)
theorem first_f:(X-C (s.P.eval 0))^s.m 0∣residue g.f:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1;have e0:=s.ce 1;have d0:=s.cd 1
 have h0:s.m 0=s.M 1:=by simp[m]
 have z:=s.first_h
 rw[h0,←taylor_power_dvd,←residue_eq] at z ⊢
 suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
  rw[residue,Polynomial.map_add,Polynomial.map_mul] at v
  exact (dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
 rw[s.shift_f]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·simpa only [pow_one] using at_zero (j:=1) (r:=s.M 1) s.cutR.deriv (by omega)
    ·exact at_zero (cutB _ B) (by change s.M 1≤ s.d+2;omega)
   ·exact at_zero (cutB _ B).deriv (by change s.M 1≤ b g B-1+3;omega)
  ·exact at_zero (cutB _ B) (by change s.M 1≤ s.e+4;omega)
 ·exact at_zero (cutB _ B).deriv (by change s.M 1≤ a g B-1+5;omega)
end
end Sect
end Curve
end
section
set_option linter.unusedSectionVars false
section
theorem cut.flip {p q:L[X]} {n:ℕ} (h:cut (p+q) n):cut p n↔cut q n:=by
 constructor
 ·intro hp
  simpa [←add_assoc,CharTwo.add_self_eq_zero] using hp.add h
 ·intro hq
  simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add hq
structure Exact (p:L[X]) (k:ℕ):Prop where
 low:cut p k
 strict: ¬cut p (k+1)
theorem Exact.ne {p:L[X]} {k:ℕ} (h:Exact p k):p≠0:=by
 intro z;exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
theorem Exact.order {p:L[X]} {k:ℕ} (h:Exact p k):rootMultiplicity 0 p=k:=by
 have lo:=(cut_ord h.ne).mp h.low
 have hi:=mt (cut_ord h.ne).mpr h.strict
 omega
theorem Exact.lo {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (c:cut (q*p^m) k)
  (kb:k≤ B+m*j):k≤ ordB B q+m*j:=by
 by_cases z:q=0
 ·simpa [ordB,z] using kb
 have R:=(cut_ord (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
 have pw (l:ℕ):rootMultiplicity 0 (p^l)=l*j:=by
  induction l with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
 rw[rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),pw] at R
 rwa [ordB,ite_eq_right z]
theorem Exact.crit {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (kb:k≤ B+m*j):
  cut (q*p^m) k↔k≤ ordB B q+m*j:=
 ⟨fun c=>h.lo c kb,fun le=>((cutB q B).mul (h.low.pow m)).down le⟩
theorem Exact.branch {p q u v:L[X]} {j k B:ℕ} (h:Exact u j) (g:Exact v j)
  (sum:Exact (u+v) j) (kb:k≤ B+2*j)
  (a:cut (p*u^4+q*u^2) k) (b:cut (p*v^4+q*v^2) k):k≤ ordB B p+4*j:=by
 have kill:cut (p*(u+v)^2) (k-2*j):=by
  have af:cut ((p*u^2+q)*u^2) k:=by convert a using 1;ring
  have bf:cut ((p*v^2+q)*v^2) k:=by convert b using 1;ring
  have aa:=(cutB (p*u^2+q) B).down (show k-2*j≤ ordB B (p*u^2+q) by
   have:=h.lo af kb;omega)
  have bb:=(cutB (p*v^2+q) B).down (show k-2*j≤ ordB B (p*v^2+q) by
   have:=g.lo bf kb;omega)
  rw[CharTwo.add_sq,mul_add]
  simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using aa.add bb
 have:=sum.lo kill (show k-2*j≤ B+2*j by omega)
 omega
namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (same:Exact (s.P+t.P) j)
  (hs:0< s.m j) (ht:0< t.m j)
include same hs ht
theorem hsquare:cut (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1):=by
 have H:s.M j=t.M j:=s.same t j same.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.h_add s.P (s.P+t.P)
 rw[←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e
 have D:=s.cutR.down (show s.M j+1≤ s.r by omega)
 exact (cut.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
  (n:=s.M j+1) (e ▸ t.cutR.down (by omega))).mp D
theorem fsquare (ha:s.M j< a g B+4*j) (hb:s.M j< b g B+2*j):
  cut (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j):=by
 let z:=s.P+t.P
 have H:s.M j=t.M j:=s.same t j same.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.f_shift s.P (s.P+t.P) s.eq
 rw[←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,←mul_add,add_comm t.P.derivative,
  ←derivative_add] at e
 have zd:cut (g.h.eval t.P*z.derivative) (s.M j+j):=(t.cutR.mul same.low.deriv).down (by omega)
 have h0:cut ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.cutR.deriv.mul same.low).down (by omega)
 have ac:cut (g.a.derivative*z^5) (s.M j+j):=by
  have x:cut g.a (a g B):=cutB _ _
  exact (x.deriv.mul (same.low.pow 5)).down (by omega)
 have bc:cut (g.b.derivative*z^3) (s.M j+j):=by
  have x:cut g.b (b g B):=cutB _ _
  exact (x.deriv.mul (same.low.pow 3)).down (by omega)
 have eq:g.E s.P*z^4+g.D s.P*z^2=g.h.eval t.P*z.derivative+
   (g.h.eval s.P).derivative*z+g.b.derivative*z^3+g.a.derivative*z^5:=by
  dsimp[z]
  rw[e]
  calc
   _=g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2+((g.h.eval s.P).derivative*(s.P+t.P)+(g.h.eval s.P).derivative*(s.P+t.P))+
     (g.b.derivative*(s.P+t.P)^3+g.b.derivative*(s.P+t.P)^3)+
     (g.a.derivative*(s.P+t.P)^5+g.a.derivative*(s.P+t.P)^5):=by
     simp[CharTwo.add_self_eq_zero]
   _=_:=by ring
 exact eq.symm ▸ ((zd.add h0).add bc).add ac
end Curve.Sect
end
namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (jp:0< j)
  (same:Exact (s.P+t.P) j) (hs:0< s.m j) (ht:0< t.m j)
include jp same hs ht
theorem active:
  (s.M j=a g B+4*j∧s.M j=b g B+2*j) ∨
  (s.M j< a g B+4*j∧s.M j< b g B+2*j∧s.M j=s.e+3*j+1∧s.M j=s.d+j+1):=by
 have r:=s.leR (j+1)
 have st:=s.step j
 have rc:=s.rc
 have a0:=s.ca j;have b0:=s.cb j
 have p:=s.hsquare t same hs ht
 have h:=p.flip
 rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at h
 change s.M j+1≤ a g B+4*j↔s.M j+1≤ b g B+2*j at h
 by_cases aa:s.M j<a g B+4*j
 ·have bb:=h.mp aa
  have pe:=(s.fsquare t same hs ht aa bb).flip
  rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at pe
  change s.M j+j≤ s.e+4*j↔s.M j+j≤ s.d+2*j at pe
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right jp.ne'
  right;omega
 left;omega
theorem fork:s.m j+t.m j≤ s.m (j-1):=by
 have H:=s.same t j same.low
 have ss:=s.step j;have tt:=t.step j;have low:=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at low
 rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 ·have la:=s.ca (j-1);have bs:=s.cb (j+1);have bt:=t.cb (j+1)
  omega
 ·have sw:Exact (t.P+s.P) j:=by rwa [add_comm]
  have ta:=t.active s jp sw ht hs
  have le:=s.ce (j-1);have ds:=s.cd (j+1);have dt:=t.cd (j+1)
  omega
theorem two (u:g.Sect B) (su:Exact (s.P+u.P) j) (tu:Exact (t.P+u.P) j)
  (hu:0< u.m j):False:=by
 have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have third:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ tu
 have rc:=s.rc;have sr:=s.leR j;have st:=s.step j;have sn:=s.leR (j+1)
 rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 ·have r:=same.branch su third (B:=B) (by omega) (s.hsquare t same hs ht) (s.hsquare u su hs hu)
  change s.M j+1≤ a g B+4*j at r
  omega
 ·have r:=same.branch su third (B:=B) (by omega) (s.fsquare t same hs ht av bv)
   (s.fsquare u su hs hu av bv)
  change s.M j+j≤ s.e+4*j at r
  omega
end Curve.Sect
namespace Curve
section
variable {g:Curve L} {B:ℕ}
def Prim (g:Curve L):=residue g.f≠0∨residue g.h≠0
theorem small_a (g:Curve L):1<(rootMultiplicity 0 g.a)→g.a.derivative.eval 0=0:=by
 intro hi
 have an:g.a≠0:=by intro z;simp[z] at hi
 have h:=((cut_ord an).mpr (show 2≤_ from hi)).deriv
 obtain ⟨q,hq⟩:=h
 rw[hq,eval_mul,eval_pow,eval_X];simp
def firstCap (g:Curve L):ℕ:=if 1< rootMultiplicity 0 g.a then 4 else 5
theorem head_poly_plus (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0∧p.natDegree≤ g.firstCap∧(p=residue g.f∨p=residue g.h)∧∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 rcases hp with h|h
 ·refine ⟨_,h,?_,Or.inl rfl,fun s=>s.first_f⟩
  simp only[firstCap,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
  split_ifs with high
  ·simp only[g.small_a high,C_0,zero_mul,zero_add]
   compute_degree!
  ·compute_degree!
 ·refine ⟨_,h,?_,Or.inr rfl,fun s=>s.first_h⟩
  have d:(residue g.h).natDegree≤4:=by
   simp only[residue,Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
   compute_degree!
  exact d.trans (by unfold firstCap;split_ifs<;>decide)
theorem head_poly (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0∧p.natDegree≤ g.firstCap∧∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 obtain ⟨p,h,d,_,s⟩:=g.head_poly_plus hp
 exact ⟨p,h,d,s⟩
namespace Sect
variable (s t:g.Sect B)
def key (s:g.Sect B) (j:ℕ):=List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem key_len (j:ℕ):(s.key j).length=j+1:=by simp[key]
theorem key0:s.key 0=[s.P.eval 0]:=by simp[key,List.ofFn_succ,coeff_zero_eq_eval_zero]
theorem keyeq (j:ℕ):s.key j=t.key j↔cut (s.P+t.P) (j+1):=by
 rw[cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro z k hk
  rw[coeff_sub,sub_eq_zero]
  have a:=congrArg (fun l:List L=>l[k]?) z
  simpa [-List.ofFn_succ,key,hk] using a
 intro h
 apply congrArg List.ofFn
 funext k
 have e:=h k.val k.isLt
 rwa [coeff_sub,sub_eq_zero] at e
theorem key_iff (j:ℕ):keyMatches (s.key j) t.P↔t.key j=s.key j:=by
 rw[t.keyeq,cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro h k hk
  rw[coeff_sub,sub_eq_zero]
  simpa [-List.ofFn_succ,key] using h ⟨k,by rw[key_len];exact hk⟩
 intro h i
 have e:=h i.val (by simpa only [key_len] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm
theorem same_m {j:ℕ} (h:s.key j=t.key j):s.m j=t.m j:=by
 have v:=(s.keyeq t j).mp h
 rw[m,m,s.same t (j+1) v,s.same t j (v.down (by omega))]
theorem head_sum (hp:g.Prim) (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑s∈S,s.m 0)≤ g.firstCap:=by
 obtain ⟨p,hp,hc,h⟩:=g.head_poly hp
 have dvd:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro e
   exact ne (inj hi hj (by simp[key0,e]))
  exact fun s _=>h s
 have d:=(natDegree_le_of_dvd dvd hp).trans hc
 rw[natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
theorem le_first (hp:g.Prim):s.m 0 ≤5:=by
 have t:=head_sum hp {s} (by simp)
 simp only[Finset.sum_singleton] at t
 exact t.trans (by unfold firstCap;split_ifs<;>decide)
theorem growth (hp:g.Prim) (j:ℕ):s.M j≤4*j+1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  by_cases z:j=0
  ·have h:=s.le_first hp
   rw[z,←s.step,zero];omega
  have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
  have d:=s.cd (j+1);have r:=s.leR (j+1)
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right z
  omega
end Sect
end
section
variable {g:Curve L} {B:ℕ} {j:ℕ}
structure Layer (g:Curve L) (B j:ℕ) where
 S:Finset (g.Sect B)
 pos:∀s∈S,0< s.m j
 inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑S
 cover:∀s:g.Sect B,0< s.m j→∃t∈S,t.key j=s.key j
namespace Layer
variable (p:Layer g B j)
def children (j:ℕ) (S:Finset (g.Sect B)) (a:g.Sect B):=S.filter (fun s=>s.key j=a.key j)
theorem sibling (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
  {s t:g.Sect B} (hs:s∈children j S a) (ht:t∈children j S a) (ne:s≠t):
  Exact (s.P+t.P) (j+1):=by
 obtain ⟨sm,se⟩:=Finset.mem_filter.mp hs
 obtain ⟨tm,te⟩:=Finset.mem_filter.mp ht
 exact ⟨(s.keyeq t j).mp (se.trans te.symm),fun h=>ne (inj sm tm ((s.keyeq t _).mpr h))⟩
theorem childBound (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B):
  (∑s∈children j S a,s.m (j+1))≤ a.m j:=by
 let A:=children j S a
 change (∑s∈A,s.m (j+1))≤_
 by_cases q:A.Nonempty
 ·obtain ⟨s,hs⟩:=q
  have act (t:g.Sect B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have h:s.m j=a.m j:=s.same_m a (Finset.mem_filter.mp hs).2
  rw[←h]
  by_cases v:∃t∈A,s≠t
  ·obtain ⟨t,ht,st⟩:=v
   have ex:=sibling S inj a hs ht st
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    ·intro hu
     by_contra! e
     exact s.two t (Nat.succ_pos j) ex (act s hs) (act t ht) u
      (sibling S inj a hs hu e.1.symm) (sibling S inj a ht hu e.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair st]
   simpa using s.fork t (Nat.succ_pos j) ex (act s hs) (act t ht)
  push_neg at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  simpa using s.conc (j+1) (Nat.succ_pos j)
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
theorem group {M:Type*} [AddCommMonoid M] (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1)) (F:g.Sect B→ M):
  (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s:=by
 have H:Set.MapsTo (fun s:g.Sect B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
  intro s hs
  have ms:=s.conc (j+1) (Nat.succ_pos j)
  simp only[Nat.succ_sub_one] at ms
  exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (pos s hs) ms))
 have a:=Finset.sum_fiberwise_of_maps_to H F
 rw[Finset.sum_image p.inj] at a
 exact a
theorem next_bound (S:Finset (g.Sect B)) (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S):
  (∑s∈S,s.m (j+1))≤∑a∈p.S,a.m j:=by
 rw[←p.group S pos]
 exact Finset.sum_le_sum (fun a _=>childBound S pos inj a)
theorem build (cap:∀S:Finset (g.Sect B),(∀s∈S,0< s.m j)→
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S→(∑s∈S,s.m j)≤5):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
 let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.Sect B),(∀s∈S,0< s.m j)∧
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S∧S.card=n)
 have ex:A.Nonempty:=by
  refine ⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
  simp
 obtain ⟨n,hn,hi⟩:=Finset.exists_max_image A id ex
 obtain ⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn
 refine ⟨⟨S,pos,inj,?_⟩,cap S pos inj⟩
 intro s hs
 by_contra! h
 have fresh:s∉S:=fun sm=>h s sm rfl
 have jp:∀t∈insert s S,0< t.m j:=by
  intro t ht;rcases Finset.mem_insert.mp ht with rfl|tm
  ·exact hs
  exact pos _ tm
 have ji:Set.InjOn (fun t:g.Sect B=>t.key j) ↑(insert s S):=by
  intro a ha b hb k
  rcases Finset.mem_insert.mp ha with rfl|ha'<;>rcases Finset.mem_insert.mp hb with rfl|hb'
  ·rfl
  ·exact False.elim (h b hb' k.symm)
  ·exact False.elim (h a ha' k)
  ·exact inj ha' hb' k
 have le:(insert s S).card≤5:=by
  apply le_trans _ (cap _ jp ji)
  simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
   (g:=fun t=>t.m j) (fun t ht=>jp t ht)
 have upper:(insert s S).card≤ S.card:=hi (insert s S).card (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),_,jp,ji,rfl⟩)
 rw[Finset.card_insert_of_notMem fresh] at upper
 omega
theorem exists_layer (g:Curve L) (hp:g.Prim) (B j:ℕ):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
 induction j with
 | zero=> exact build (fun S _ inj=>(Sect.head_sum hp S inj).trans (by unfold firstCap;split_ifs<;> decide))
 | succ j ih=>
  obtain ⟨p,hp⟩:=ih
  exact build (fun S pos inj=>(p.next_bound S pos inj).trans hp)
end Layer
end
end Curve
section
def frac (j:ℕ) (u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
theorem frac_nn (j:ℕ) (u:ℝ):0≤ frac j u:=by
 unfold frac
 exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
theorem frac_eq {j:ℕ} {u:ℝ} (low:u≤ j):frac j u=0:=by
 unfold frac
 rw[min_eq_right low,min_eq_right (low.trans (by norm_num)),sub_self]
namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)
def fee (s:g.Sect B) (n:ℕ) (z:ℝ):ℝ:= ∑j∈Finset.range n,(s.m j:ℝ)*frac j z
theorem fee_step (j:ℕ) (z:ℝ):
  s.fee (j+1) z=s.fee j z+s.m j*frac j z:=Finset.sum_range_succ _ _
theorem fee_eq {z:ℝ} {j:ℕ} (le:(j:ℝ)≤ z):s.fee j z=s.M j:=by
 induction j with
 | zero=>simp[fee]
 | succ j ih=>
  have h:(j:ℝ)≤ z:=le_trans (by norm_num) le
  rw[s.fee_step,ih h,frac,min_eq_left le,min_eq_left h,←s.step,Nat.cast_succ,Nat.cast_add];ring
theorem affine (z:ℝ) (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j)
  (n:ℕ):s.fee n z≤a+b*min (n:ℝ) z:=by
 induction n with
 | zero=>
  simp only[fee,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left zn,mul_zero,add_zero]
  have h:=bound 0
  simp only[zero,Nat.cast_zero,mul_zero,add_zero] at h
  exact h
 | succ n ih=>
  rcases le_total z (n:ℝ) with lo|hi
  ·have h:z≤((n+1:ℕ):ℝ):=lo.trans (by norm_num)
   rw[s.fee_step,frac_eq lo,mul_zero,add_zero,min_eq_right h]
   rwa [min_eq_right lo] at ih
  rcases le_total ((n+1:ℕ):ℝ) z with be|mid
  ·rw[s.fee_eq be,min_eq_left be]
   exact bound _
  rw[s.fee_step,s.fee_eq hi,frac,min_eq_left hi,min_eq_right mid]
  have first:=bound n
  have second:=bound (n+1)
  rw[←s.step,Nat.cast_add,Nat.cast_succ] at second
  have i:=mul_le_mul_of_nonneg_right first (sub_nonneg.mpr mid)
  have k:=mul_le_mul_of_nonneg_right second (sub_nonneg.mpr hi)
  rw[Nat.cast_succ] at i
  linarith
theorem fee_le {z:ℝ} (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j):
  s.fee B z≤ a+b*z:=
 (s.affine z zn bn bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) bn))
theorem fee_zero:s.fee B 0=0:=by
 exact Finset.sum_eq_zero (fun j _=>by rw[frac_eq (show (0:ℝ)≤ j by positivity),mul_zero])
theorem small (hp:g.Prim) {z:ℝ} (zn:0≤ z):s.fee B z≤1+4*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_comm];exact_mod_cast s.growth hp j)
theorem fee_r {z:ℝ} (zn:0≤ z):s.fee B z≤ s.r:=by
 simpa using s.fee_le zn (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
theorem fee_a {z:ℝ} (zn:0≤ z):s.fee B z≤ a g B+4*z:=
 s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.ca j)
theorem fee_b {z:ℝ} (zn:0≤ z):s.fee B z≤ b g B+2*z:=
 s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.cb j)
theorem fee_e {z:ℝ} (zn:0≤ z):s.fee B z≤ s.e+1+3*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_right_comm];exact_mod_cast s.ce j)
theorem fee_d {z:ℝ} (zn:0≤ z):s.fee B z≤ s.d+1+1*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_right_comm,one_mul];exact_mod_cast s.cd j)
end Curve.Sect
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
structure Factors (g:Curve L) (m:Measure L) where
 θ:Fin 4 → Ext L
 V:ℝ
 zero:0≤V
 cap:V ≤ if g.a=0 then 0 else (g.a.rootMultiplicity 0:ℝ)
 root:∀ j,(g.h.map (emb L)).eval (θ j)=0
 fn:∀ j,(g.f.map (emb L)).eval (θ j)≠0
 many:((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ) =
  5*V + ∑ j,(m.val ((g.f.map (emb L)).eval (θ j))-5*min 0 (m.val (θ j)))
 val:∀ P:L[X],g.h.eval P≠0 →
  ((g.h.eval P).rootMultiplicity 0:ℝ)=V + ∑ j,max 0 (m.val (emb L P+θ j))
omit [CharP L 2] in
private theorem emb_ne {p:L[X]} (hp:p≠0):emb L p≠0:=by
 intro e
 apply hp
 apply IsFractionRing.injective L[X] (FractionRing L[X])
 apply (algebraMap (FractionRing L[X]) (Ext L)).injective
 rw[map_zero,map_zero]
 exact e
theorem measure_zero_exists (L:Type) [Field L] [CharP L 2]:∃ m:Measure L,m.val 0=0:=by
 obtain ⟨m⟩:=measure_exists L
 let v:Ext L → ℝ:=fun u => if u=0 then 0 else m.val u
 have vn {u:Ext L} (h:u≠0):v u=m.val u:=ite_eq_right h
 refine ⟨⟨v, ?_, ?_, ?_⟩,ite_eq_left rfl⟩
 ·intro u z hu hz
  rw[vn (mul_ne_zero hu hz),vn hu,vn hz,m.prod hu hz]
 ·intro u z s hu hz
  by_cases hn:u+z=0
  ·exact Or.inl hn
  rw[vn hn]
  apply m.add
  ·by_cases he:u=0
   ·exact Or.inl he
   rwa [vn he] at hu
  ·by_cases he:z=0
   ·exact Or.inl he
   rwa [vn he] at hz
 ·intro p hp
  rw[vn (emb_ne hp),m.pol hp]
private theorem split4 {K:Type} [Field K] [CharP K 2] [IsAlgClosed K]
  (a b c:K) (ha:a≠0) :
  ∃ x y:K,b=a*(x^2+y^2)∧c=a*x^2*y^2:=by
 let q:K[X]:=C a*X^4+(C b*X^2+C c)
 have dn:q.natDegree=4:=by
  have d:(C a*X^4).natDegree=4:=by rw[natDegree_C_mul ha,natDegree_X_pow]
  unfold q
  rw[natDegree_add_eq_left_of_natDegree_lt,d]
  rw[d]
  exact lt_of_le_of_lt (show (C b*X^2+C c).natDegree≤2 by compute_degree) (by decide)
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root q (by
  intro h
  have hz:q.natDegree=0:=natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega)
 change q.eval x=0 at hx
 simp only[q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (b/a+x^2) (n:=2) (by decide)
 refine ⟨x,y,?_,?_⟩
 ·rw[hy,add_left_comm,CharTwo.add_self_eq_zero,add_zero,mul_div_cancel₀ _ ha]
 ·have zz:a*x^4+b*x^2=c:=by
   rw[← add_assoc] at hx
   exact (add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
  rw[← zz,hy]
  calc
   _=a*x^2*x^2+x^2*(a*(b/a)):=by rw[mul_div_cancel₀ _ ha];ring
   _=_:=by ring
private theorem factor4 {K:Type} [Field K] [CharP K 2] (a b c x y:K)
  (hb:b=a*(x^2+y^2)) (hc:c=a*x^2*y^2) :
  C a*X^4+C b*X^2+C c=C a*((X-C x)^2*(X-C y)^2):=by
 rw[hb,hc,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq]
 simp only[map_mul,map_add,map_pow]
 ring
private theorem res4 {K:Type} [Field K] (a x y:K)
  (F:K[X]) (hf:F.natDegree≤5) :
  resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4 =
   a^5*(F.eval x)^2*(F.eval y)^2:=by
 have he:=resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 hf
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at he
 rw[resultant_C_mul_right,he,resultant_X_sub_C_pow_right F x 5 2 hf,
  resultant_X_sub_C_pow_right F y 5 2 hf]
 ring
omit [CharP L 2] in
private theorem emb_nonnegative (m:Measure L) (mz:m.val 0=0) (p:L[X]) :
  0 ≤ m.val (emb L p):=by
 by_cases z:p=0
 ·rw[z,map_zero,mz]
 rw[m.pol z]
 positivity
omit [CharP L 2] in
private theorem sq_m (m:Measure L) {x:Ext L} (h:x≠0) :
  m.val (x^2)=2*m.val x:=by rw[sq,m.prod h h,two_mul]
private theorem five_m (m:Measure L) {x:Ext L} (h:x≠0) :
  m.val (x^5)=5*m.val x:=by
 have h2:=pow_ne_zero 2 h
 rw[show x^5=x^2*x^2*x by ring,m.prod (mul_ne_zero h2 h2) h,m.prod h2 h2,sq_m m h]
 ring
private theorem strict_add_m (m:Measure L)
  {x y:Ext L} (xn:x≠0) (h:m.val x < m.val y) :
  x+y≠0∧m.val (x+y)=m.val x:=by
 have hn:x+y≠0:=by
  intro he
  have e:=add_eq_zero_iff_eq_neg.mp he
  rw[CharTwo.neg_eq] at e
  exact h.ne (congrArg m.val e)
 refine ⟨hn,le_antisymm ?_ ((m.add (u:=x) (v:=y) (s:=m.val x) (Or.inr le_rfl) (Or.inr h.le)).resolve_left hn)⟩
 by_contra! h'
 have d:=m.add (u:=x+y) (v:=y) (s:=min (m.val (x+y)) (m.val y))
  (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d
 exact (not_le_of_gt (lt_min h' h)) (d.resolve_left xn)
private theorem add_order (m:Measure L) (mz:m.val 0=0) (p:L[X])
  (x:Ext L) (h:emb L p+x≠0) :
  m.val (emb L p+x)=min 0 (m.val x)+max 0 (m.val (emb L p+x)):=by
 have hp:=emb_nonnegative m mz p
 rcases le_or_gt 0 (m.val x) with hx|hx
 ·have u:=(m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr hp) (Or.inr hx)).resolve_left h
  rw[min_eq_left hx,max_eq_right u,zero_add]
 ·have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact lt_irrefl _ hx
  rw[add_comm,(strict_add_m m xn (hx.trans_le hp)).2,min_eq_right hx.le,max_eq_left hx.le,add_zero]
private theorem mixed_nonnegative (m:Measure L) (mz:m.val 0=0)
  {a b:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hx:m.val x<0) (hy:0 ≤ m.val y):0 ≤ m.val (emb L a)+2*m.val x:=by
 have xn:x≠0:=by
  intro he
  rw[he,mz] at hx
  exact (lt_irrefl _) hx
 obtain ⟨n,d⟩:=strict_add_m m xn (hx.trans_le hy)
 have hc:=emb_nonnegative m mz b
 rw[hb,← CharTwo.add_sq,m.prod (emb_ne ha) (pow_ne_zero _ n),sq_m m n,d] at hc
 exact hc
private theorem scale_nonnegative (m:Measure L) (mz:m.val 0=0)
  {a b c:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hc:emb L c=emb L a*x^2*y^2) :
  0 ≤ m.val (emb L a)+2*min 0 (m.val x)+2*min 0 (m.val y):=by
 rcases le_or_gt 0 (m.val x) with hx|hx<;>rcases le_or_gt 0 (m.val y) with hy|hy
 ·rw[min_eq_left hx,min_eq_left hy,mul_zero,add_zero,add_zero]
  exact emb_nonnegative m mz a
 ·rw[min_eq_left hx,min_eq_right hy.le,mul_zero,add_zero]
  rw[add_comm (x^2)] at hb
  exact mixed_nonnegative m mz ha hb hy hx
 ·rw[min_eq_right hx.le,min_eq_left hy,mul_zero,add_zero]
  exact mixed_nonnegative m mz ha hb hx hy
 ·have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact (lt_irrefl _) hx
  have yn:y≠0:=by
   intro he
   rw[he,mz] at hy
   exact (lt_irrefl _) hy
  rw[min_eq_right hx.le,min_eq_right hy.le]
  have h:=emb_nonnegative m mz c
  rw[hc,m.prod (mul_ne_zero (emb_ne ha) (pow_ne_zero _ xn)) (pow_ne_zero _ yn),
   m.prod (emb_ne ha) (pow_ne_zero _ xn),sq_m m xn,sq_m m yn] at h
  exact h
theorem factors_exists (g:Curve L) (m:Measure L) (mz:m.val 0=0)
  (ha:g.a≠0) (rn:resultant g.f g.h 5 4≠0):Nonempty (Factors g m):=by
 let a:=emb L g.a
 let F:=g.f.map (emb L)
 have an:a≠0:=emb_ne ha
 obtain ⟨x,y,hb,hc⟩:=split4 a (emb L g.b) (emb L g.c) an
 have hh:g.h.map (emb L)=C a*((X-C x)^2*(X-C y)^2):=by
  simp only[Curve.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
  exact factor4 _ _ _ _ _ hb hc
 have fd:F.natDegree≤5:=by
  apply natDegree_map_le.trans
  unfold Curve.f
  compute_degree
 have er:emb L (resultant g.f g.h 5 4)=a^5*(F.eval x)^2*(F.eval y)^2:=by
  rw[← resultant_map_map,hh]
  exact res4 a x y F fd
 have nn:=emb_ne rn
 rw[er] at nn
 have fx:F.eval x≠0:=by intro e; rw[e,zero_pow (by decide:2≠0),mul_zero,zero_mul] at nn; contradiction
 have fy:F.eval y≠0:=by intro e; rw[e,zero_pow (by decide:2≠0),mul_zero] at nn; contradiction
 let V:=m.val a+2*min 0 (m.val x)+2*min 0 (m.val y)
 let t:Fin 4 → Ext L := ![x,x,y,y]
 have cases' (j:Fin 4):t j=x∨t j=y:=by
  fin_cases j<;>simp[t]
 have sumt (f:Ext L → ℝ) : ∑ j,f (t j)=2*f x+2*f y:=by
  rw[Fin.sum_univ_four]
  change f x+f x+f y+f y=_
  ring
 refine ⟨⟨t,V,scale_nonnegative m mz ha hb hc,?_,?_,?_,?_,?_⟩⟩
 ·rw[ite_eq_right ha,← m.pol ha]
  change V ≤ m.val a
  unfold V
  linarith [min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
 ·intro j
  rw[hh]
  rcases cases' j with e|e<;>rw[e]<;>simp
 ·intro j
  change F.eval (t j)≠0
  rcases cases' j with e|e
  ·rwa [e]
  ·rwa [e]
 ·rw[← m.pol rn,er,m.prod (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ fx)) (pow_ne_zero _ fy),
   m.prod (pow_ne_zero _ an) (pow_ne_zero _ fx),five_m m an,sq_m m fx,sq_m m fy,
   sumt (fun z => m.val ((g.f.map (emb L)).eval z)-5*min 0 (m.val z))]
  unfold V F
  ring
 ·intro p hp
  have e:emb L (g.h.eval p)=a*((emb L p+x)^2*(emb L p+y)^2):=by
   rw[← eval_map_apply,hh]
   simp only[eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
  have hn:=emb_ne hp
  rw[e] at hn
  have nx:emb L p+x≠0:=by intro z; simp[z] at hn
  have ny:emb L p+y≠0:=by intro z; simp[z] at hn
  rw[← m.pol hp,e,m.prod an (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)),
   m.prod (pow_ne_zero _ nx) (pow_ne_zero _ ny),sq_m m nx,sq_m m ny,
   sumt (fun z => max 0 (m.val (emb L p+z)))]
  unfold V
  linarith [add_order m mz p x nx,add_order m mz p y ny]
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end UnitFourthFactors49

section UnitFourthJetMark49
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Measure
variable (m:Measure L)
def low (m:Measure L) (x:Ext L) (r:ℝ):Prop:=x=0∨r≤ m.val x
lemma injective:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
theorem low_poly {p:L[X]} {j:ℕ} (d:cut p j):m.low (emb L p) j:=by
 by_cases z:p=0
 ·exact Or.inl (by rw[z,map_zero])
 right
 rw[m.pol z]
 exact_mod_cast (cut_ord z).mp d
variable {m:Measure L} {x y:Ext L} {a b:ℝ}
lemma low.weaken (h:m.low x a) (le:b≤ a):m.low x b:=h.imp_right (le.trans ·)
lemma low.plus (h:m.low x a) (k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul (h:m.low x a) (k:m.low y b):m.low (x*y) (a+b):=by
 by_cases u:x=0
 ·exact Or.inl (by simp[u])
 by_cases v:y=0
 ·exact Or.inl (by simp[v])
 right;rw[m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow (h:m.low x a) (j:ℕ):m.low (x^j) (j*a):=by
 induction j with
 | zero=>
  rw[pow_zero,Nat.cast_zero,zero_mul]
  simpa using m.low_poly (p:=1) (j:=0) (by simp[cut])
 | succ j ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul h
lemma low.bound (h:m.low x a) (n:x≠0):a≤ m.val x:=h.resolve_left n
variable (m:Measure L)
def dist (m:Measure L) (p:L[X]) (θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
theorem dist_nn (p:L[X]) (θ:Ext L):0≤ m.dist p θ:=le_max_left _ _
theorem dist_symm {p q:L[X]} {j:ℕ} (d:cut (p+q) j)
  (θ:Ext L) (n:emb L p+θ≠0):
  min (j:ℝ) (m.dist q θ)≤ m.dist p θ:=by
 by_cases z:m.val (emb L q+θ)≤0
 ·simp only[dist,max_eq_left z]
  exact (min_le_right _ _).trans (le_max_left _ _)
 have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
 have l:=((m.low_poly d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _))
 rw[map_add,add_assoc,←add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l
 exact (l.bound n).trans (le_max_right _ _)
lemma dist_share {p q:L[X]} {j:ℕ} {θ:Ext L}
  (a:(j:ℝ)< m.dist p θ) (b:(j:ℝ)< m.dist q θ):cut (p+q) (j+1):=by
 let t:=min (m.dist p θ) (m.dist q θ)
 have t0:(j:ℝ)< t:=lt_min a b
 have P:m.low (emb L p+θ) t:=by
  have v:=(lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have Q:m.low (emb L q+θ) t:=by
  have v:=(lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have w:=P.plus Q
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,←map_add] at w
 by_cases z:p+q=0
 ·exact z ▸ dvd_zero _
 have h:=t0.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
 rw[m.pol z] at h
 exact (cut_ord z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))
theorem test {c:L} (cn:c≠0) (j:ℕ):
  m.val (emb L (C c*X^j))=j:=by
 have n:C c≠(0:L[X]):=C_ne_zero.mpr cn
 rw[m.pol (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
 conv_lhs=> rw[←sub_zero (X:L[X]),←C_0]
 simp only[rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]
theorem avoid [Infinite L] (p:L[X]) (j:ℕ) (H:BiPoly L) (hn:H≠0) (θ:Fin 4→ Ext L):
  ∃q:L[X],cut (p+q) j∧H.eval q≠0∧∀i,m.dist q (θ i)≤ j:=by
 let u:=fun c:L=>p+C c*X^j
 have inj:Function.Injective u:=by
  intro a b h
  exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
 let W:=fun i:Fin 4=>{a:L| (j:ℝ)< m.dist (u a) (θ i)}
 have sub (i:Fin 4):(W i).Subsingleton:=by
  intro a ha b hb
  have d:=m.dist_share (p:=u a) (q:=u b) (j:=j) (θ:=θ i) ha hb
  by_contra v
  have h:a+b≠0:=by rwa [←CharTwo.sub_eq_add,sub_ne_zero]
  have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero)
  unfold u at d
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul,←map_add] at d
  have low:=(m.low_poly d).bound (fun z=>n (injective (by rwa [map_zero])))
  rw[m.test h j,Nat.cast_succ] at low
  linarith
 have bad:=(Set.finite_iUnion (fun i=>(sub i).finite)).union
  ((finite_setOfPred_isRoot hn).preimage inj.injOn)
 obtain ⟨a,ok⟩:=bad.exists_notMem
 refine ⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
 unfold u;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
namespace Factors
variable {g:Curve L} {m:Measure L} {B:ℕ} (f:Factors g m) (s:g.Sect B)
theorem away (i:Fin 4):emb L s.P+f.θ i≠0:=by
 intro z
 have e:=eq_neg_of_add_eq_zero_left z
 rw[CharTwo.neg_eq] at e
 have q:emb L (g.h.eval s.P)=0:=by
  rw[←eval_map_apply,e,f.root]
 exact s.good (Measure.injective (by rwa [map_zero]))
def H (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:=
 (if j=0 then 0 else f.V) + ∑i,min (j:ℝ) (m.dist s.P (f.θ i))
def gap (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:=f.H s j-s.M j
theorem head:f.H s 0=0:=by
 unfold H
 simp only[Nat.cast_zero,↓reduceIte,zero_add]
 exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.dist_nn _ _))
@[simp] theorem start:f.gap s 0=0:=by rw[gap,f.head,s.zero,Nat.cast_zero,sub_zero]
theorem same {t:g.Sect B} {j:ℕ} (q:cut (s.P+t.P) j):f.gap s j=f.gap t j:=by
 rw[gap,gap,s.same t j q,H,H]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 exact le_antisymm (le_min (min_le_left _ _) (m.dist_symm (by rwa [add_comm]) _ (f.away t i)))
  (le_min (min_le_left _ _) (m.dist_symm q _ (f.away s i)))
theorem nonneg [Infinite L] (j:ℕ):0≤ f.gap s j:=by
 by_cases z:j=0
 ·rw[z,f.start]
 have hn:g.h≠0:=fun v=>s.good (by rw[v,eval_zero])
 obtain ⟨p,hp,pn,h⟩:=m.avoid s.P j g.h hn f.θ
 have A:cut g.a (Curve.Sect.a g B):=cutB _ _
 have B':cut g.b (Curve.Sect.b g B):=cutB _ _
 have d:=((s.cutR.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
   ((B'.mul (hp.pow 2)).down (s.cb j))
 rw[←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at d
 have top:(s.M j:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp d
 rw[gap,H,if_neg z]
 apply sub_nonneg.mpr
 rw[f.val p pn] at top
 apply top.trans
 apply add_le_add le_rfl
 refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
 have w:=m.dist_symm hp (f.θ i) (f.away s i)
 rw[min_eq_right (h i)] at w
 exact w
theorem plusV (hp:g.Prim) (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑t∈S,(t.m 0:ℝ)*f.V)≤4*f.V+1:=by
 have h:(∑t∈S,(t.m 0:ℝ))≤(g.firstCap:ℝ):=by exact_mod_cast Curve.Sect.head_sum hp S inj
 rw[←Finset.sum_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.firstCap
 split_ifs with high
 ·norm_num
 have upper:f.V≤1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
end Factors
section
variable {g:Curve L} {m:Measure L} {B:ℕ}
lemma Measure.low_deriv (m:Measure L) {p:L[X]} {n:ℕ} (h:cut p n):
  m.low (emb L p.derivative) ((n:ℝ)-1):=by
 apply (m.low_poly h.deriv).weaken
 have e:(n:ℝ)≤((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n≤ n-1+1 by omega)
 linarith
lemma Measure.any (m:Measure L) (p:L[X]):m.low (emb L p) 0:=by
 simpa using m.low_poly (p:=p) (j:=0) (by simp[cut])
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
def F (f:Factors g m) (i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
theorem F_nn (i:Fin 4):0≤ f.F i:=by
 let t:=min 0 (m.val (f.θ i))
 have neg:t≤0:=min_le_left _ _
 have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _)
 rw[F,sub_nonneg]
 apply Measure.low.bound _ (f.fn i)
 change m.low _ (5*t)
 simp only[Curve.f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  eval_mul,eval_add,eval_C,eval_X,eval_pow]
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.any _).mul (x.pow 5)).weaken (by norm_num)
     ·exact ((m.any _).mul (x.pow 4)).weaken (by norm_num;linarith)
    ·exact ((m.any _).mul (x.pow 3)).weaken (by norm_num;linarith)
   ·exact ((m.any _).mul (x.pow 2)).weaken (by norm_num;linarith)
  ·exact ((m.any _).mul x).weaken (by linarith)
 ·exact (m.any _).weaken (by linarith)
theorem shift_eval (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  (g.f.map (emb L)).eval (f.θ i)=
  emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
   emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
 have h:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval z) s.shift_f
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
 have k:emb L s.P+z=f.θ i:=by rw[e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rwa [k,f.root,zero_mul,add_zero] at h
theorem gain (i:Fin 4) (a:0< m.dist s.P (f.θ i)):
  s.fee B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1≤ f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0≤ t:=a.le
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.shift_eval s i z rfl]
 change m.low _ (s.fee B t+t-1)
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·exact ((m.low_deriv s.cutR).mul zt).weaken (by linarith [s.fee_r tn])
    ·have d:cut (g.D s.P) s.d:=cutB _ _
     exact ((m.low_poly d).mul (zt.pow 2)).weaken (by norm_num;linarith [s.fee_d tn])
   ·have d:cut g.b (Curve.Sect.b g B):=cutB _ _
    exact ((m.low_deriv d).mul (zt.pow 3)).weaken (by norm_num;linarith [s.fee_b tn])
  ·have d:cut (g.E s.P) s.e:=cutB _ _
   exact ((m.low_poly d).mul (zt.pow 4)).weaken (by norm_num;linarith [s.fee_e tn])
 ·have d:cut g.a (Curve.Sect.a g B):=cutB _ _
  exact ((m.low_deriv d).mul (zt.pow 5)).weaken (by norm_num;linarith [s.fee_a tn])
theorem fee_cap (hp:g.Prim) (i:Fin 4):
  5*s.fee B (m.dist s.P (f.θ i))≤4*f.F i+5:=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i]
 linarith [s.small hp pos.le,f.gain s i pos]
end Factors
end
namespace Curve
structure Forest (g:Curve L) (B:ℕ) where
 row: ∀j,Layer g B j
 hp:g.Prim
def plant (g:Curve L) (B:ℕ) (hp:g.Prim):Forest g B:=
 ⟨fun j=>(Layer.exists_layer g hp B j).choose,hp⟩
namespace Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)
def S (p:Forest g B) (j:ℕ):Finset (g.Sect B):=(p.row j).S
def carry (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*f.gap s j
theorem carry_next [Infinite L] (j:ℕ):
  p.carry f (j+1)≤∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[←a.group b.S b.pos]
 apply Finset.sum_le_sum
 intro t _
 have bound:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))≤ t.m j:=by
  exact_mod_cast Layer.childBound b.S b.pos b.inj t
 apply le_trans _ (mul_le_mul_of_nonneg_right bound (f.nonneg t _))
 rw[Finset.sum_mul]
 apply Finset.sum_le_sum
 intro s hs
 have e:=(Finset.mem_filter.mp hs).2
 exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.same s ((s.keyeq t j).mp e)))
def E (p:Forest g B) (j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def price (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)
theorem local_eq (s:g.Sect B) (j:ℕ):
  (s.m j:ℝ)^2+(s.m j:ℝ)*f.gap s (j+1)=
  (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.gap s j:=by
 rw[Factors.gap,Factors.gap,←s.step,Nat.cast_add];ring
theorem move [Infinite L] (j:ℕ):p.E j+p.carry f (j+1)≤ p.price f j+p.carry f j:=by
 apply le_trans (add_le_add le_rfl (p.carry_next f j))
 rw[E,price,carry,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 exact le_of_eq (Finset.sum_congr rfl (fun s _=>local_eq f s j))
theorem total_le [Infinite L]:
  (∑j∈Finset.range B,p.E j)≤∑j∈Finset.range B,p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n≤∑j∈Finset.range n,p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.move f j]
 have q:0≤ p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right q) (e B)
def root (p:Forest g B) (m:Measure L) (θ:Ext L) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*frac j (m.dist s.P θ)
theorem sum_step (j:ℕ):
  p.price f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
   ∑i,p.root m (f.θ i) j:=by
 have loc (s:g.Sect B):(s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
  (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*frac j (m.dist s.P (f.θ i)):=by
   simp only[Factors.H,Nat.succ_ne_zero,ite_false,frac,←Finset.mul_sum,Finset.sum_sub_distrib]
   split_ifs<;>ring
 unfold price
 rw[Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>loc s),Finset.sum_add_distrib,Finset.sum_comm
  (s:=p.S j) (t:=Finset.univ)]
 unfold root
 by_cases z:j=0<;>simp[z]
end Forest
end Curve
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)
section
theorem one (m:Measure L) (θ:Ext L) (t:g.Sect B) (j:ℕ)
  (best:∀s∈p.S j,m.dist s.P θ≤ m.dist t.P θ):
  p.root m θ j≤(t.m j:ℝ)*frac j (m.dist t.P θ):=by
 by_cases z:∃s∈p.S j,(j:ℝ)< m.dist s.P θ
 ·obtain ⟨s,hs,pos⟩:=z
  have d:s.key j=t.key j:=(s.keyeq t j).mpr (m.dist_share pos (pos.trans_le (best s hs)))
  unfold root
  rw[Finset.sum_eq_single_of_mem s hs]
  ·rw[s.same_m t d]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   unfold frac
   rw[min_eq_left pos.le,min_eq_left (pos.le.trans (best s hs))]
   exact sub_le_sub_right (min_le_min le_rfl (best s hs)) _
  intro a ha ne
  have l:m.dist a.P θ≤ j:=by
   by_contra! h
   exact ne ((p.row j).inj ha hs ((a.keyeq s j).mpr (m.dist_share h pos)))
  rw[frac_eq l,mul_zero]
 push Not at z
 unfold root
 rw[Finset.sum_eq_zero (fun s hs=>by rw[frac_eq (z s hs),mul_zero])]
 exact mul_nonneg (by positivity) (frac_nn _ _)
theorem root_le (i:Fin 4):
  5*(∑j∈Finset.range B,p.root m (f.θ i) j)≤4*f.F i+5:=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (f.fee_cap t p.hp i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i]
theorem total_roots:
  5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le f i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
theorem total_price:
  5*(∑j∈Finset.range B,p.price f j)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.total_roots f
 unfold Factors.F at u
 linarith
include f in
theorem budget [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤5 by norm_num)).trans (p.total_price f)
 unfold E at h
 exact_mod_cast h
end
section
def keys (p:Forest g B) (j:ℕ):Finset (List L):=(p.S j).image (fun s=>s.key j)
def words (p:Forest g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units (p:Forest g B) (k:List L):ℕ:=
 if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
theorem units_eval (j:ℕ) (s:g.Sect B) (hs:s∈p.S j):p.units (s.key j)=s.m j:=by
 unfold units;simp only[Sect.key_len,Nat.add_sub_cancel]
 have h:∃t∈p.S j,t.key j=s.key j:=⟨s,hs,rfl⟩
 rw[dif_pos h]
 exact h.choose.same_m s h.choose_spec.2
theorem mem {k:List L} (h:k∈p.words): ∃j,∃s∈p.S j,s.key j=k:=by
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
 exact ⟨j,Finset.mem_image.mp hj⟩
def deck (p:Forest g B):Deck L where
 keys:=p.words
 wt:=fun k=>10000*p.units k
 pos:=by
  intro k hk
  obtain ⟨j,s,_,rfl⟩:=p.mem hk
  intro h
  have e:=congrArg List.length h
  simp at e
 unit:=by
  intro k hk
  obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.units_eval _ _ hs]
  have:=(p.row j).pos s hs
  exact ⟨by omega,⟨2000*s.m j,by ring⟩⟩
theorem sum (F:List L→ℕ):
  (∑k∈p.deck.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
 have dis:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨t,_,e⟩:=Finset.mem_image.mp hl
  exact ne (by simpa using (congrArg List.length e).symm)
 change (∑k∈p.words,F k)=_
 rw[words,Finset.sum_biUnion dis]
 exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)
theorem weight (j:ℕ) (s:g.Sect B) (hs:s∈p.S j):
  p.deck.wt (s.key j)=10000*s.m j:=congrArg (10000*·) (p.units_eval _ _ hs)
theorem cost:
  p.deck.cost=10000^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
 rw[Deck.cost,p.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl (fun s hs=>by rw[p.weight j s hs,mul_pow])
theorem reward_at (t:g.Sect B) (j:ℕ):
  (∑s∈p.S j,if keyMatches (s.key j) t.P then p.deck.wt (s.key j) else 0)=10000*t.m j:=by
 by_cases z:0< t.m j
 ·obtain ⟨s,hs,e⟩:=(p.row j).cover t z
  change s∈p.S j at hs
  rw[Finset.sum_eq_single_of_mem s hs,if_pos ((s.key_iff t _).mpr e.symm),
   p.weight _ _ hs,s.same_m t e]
  intro u hu ne
  refine if_neg (fun h=>ne ((p.row j).inj hu hs ?_))
  exact ((u.key_iff t j).mp h).symm.trans e.symm
 have h:t.m j=0:=by omega
 rw[h,mul_zero]
 apply Finset.sum_eq_zero
 intro s hs
 refine if_neg (fun a=>?_ )
 have e:=t.same_m s ((s.key_iff t j).mp a)
 exact z (e.symm ▸ (p.row j).pos s hs)
theorem reward (t:g.Sect B):p.deck.reward t.P=10000*t.r:=by
 have total (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,t.step]
 rw[Deck.reward,p.sum,←t.full,←total,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun j _=>p.reward_at t j)
theorem count (t:g.Sect B):p.deck.count t.P≤ t.r:=by
 suffices q:10000*p.deck.count t.P≤ p.deck.reward t.P by rw[p.reward t] at q;omega
 rw[Deck.count,Deck.reward,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro k hk
 split_ifs
 ·obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.weight _ _ hs]
  have:=(p.row j).pos s hs
  omega
 simp
end
end Curve.Forest
section
def bcut (q:BiPoly L) (n:ℕ):Prop:=C (X:L[X])^n∣q
lemma bcut.add {p q:BiPoly L} {n:ℕ} (a:bcut p n) (b:bcut q n):bcut (p+q) n:=dvd_add a b
lemma bcut.mul {p q:BiPoly L} {n j:ℕ} (a:bcut p n) (b:bcut q j):bcut (p*q) (n+j):=by
 unfold bcut;rw[pow_add];exact mul_dvd_mul a b
lemma bcut.pow {p:BiPoly L} {n:ℕ} (a:bcut p n) (k:ℕ):bcut (p^k) (k*n):=by
 unfold bcut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma bcut.down {p:BiPoly L} {n j:ℕ} (a:bcut p n) (le:j≤ n):bcut p j:=
 dvd_trans (pow_dvd_pow _ le) a
lemma cut.lift {p:L[X]} {n:ℕ} (q:cut p n):bcut (C p) n:=by
 unfold bcut;rw[←map_pow];exact map_dvd C q
lemma bcut.comp {p:BiPoly L} {n:ℕ} (a:bcut p n) (q:BiPoly L):bcut (p.comp q) n:=by
 obtain ⟨r,h⟩:=a
 rw[h,mul_comp,pow_comp,C_comp];exact dvd_mul_right _ _
lemma bcut.see {p:BiPoly L} {n:ℕ} (a:bcut p n) (j:ℕ):cut (p.coeff j) n:=by
 unfold bcut at a
 rw[←map_pow,C_dvd_iff_dvd_coeff] at a
 exact a j
lemma bcut.ord {p:BiPoly L} {n:ℕ} (a:bcut (blow p) n):OrdinaryOrder p n:=by
 intro i j ij
 have v:=a.see j
 rw[blow_coeff] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
lemma bcut.offset (p:BiPoly L) (r:L[X]) (n:ℕ):
  bcut (p.comp (C (X*r)+C (X:L[X])*X)) n↔bcut (blow p) n:=by
 constructor
 ·intro h
  have e:=h.comp (X-C r)
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e
  rw[show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
  exact e
 intro h
 have e:=h.comp (X+C r)
 change bcut ((p.comp (C X*X)).comp _) _ at e
 rw[comp_assoc,mul_comp,C_comp,X_comp] at e
 rw[map_mul,←show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
 exact e
lemma xcut {P:L[X]} (f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact f)
namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)
theorem h_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
  bcut (g.h.comp (C s.P+Z')) (s.M j):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_h
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 exact ((s.cutR.lift.down (s.leR j)).add
  (((cutB g.a B).lift.mul (sz.pow 4)).down (s.ca j))).add
   (((cutB g.b B).lift.mul (sz.pow 2)).down (s.cb j))
theorem f_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
  bcut (g.f.comp (C s.P+Z')+g.h.comp (C s.P+Z')*C s.P.derivative) (s.M j+j-1):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_f
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 have aa:=s.ca j;have bb:=s.cb j;have rr:=s.leR j;have dp:=s.cd j;have ep:=s.ce j
 have A:cut g.a (a g B):=cutB _ _
 have B':cut g.b (b g B):=cutB _ _
 have D:cut (g.D s.P) s.d:=cutB _ _
 have E:cut (g.E s.P) s.e:=cutB _ _
 exact ((((s.cutR.deriv.lift.mul sz).down (by omega) |>.add
  ((D.lift.mul (sz.pow 2)).down (by omega))).add
  ((B'.deriv.lift.mul (sz.pow 3)).down (by omega))).add
  ((E.lift.mul (sz.pow 4)).down (by omega))).add
  ((A.deriv.lift.mul (sz.pow 5)).down (by omega))
theorem head_exact {n:ℕ} (fit:s.P.eval 0=0)
  (ex:¬OrdinaryOrder g.f (n+1)∨¬OrdinaryOrder g.h (n+1)):s.m 0≤ n:=by
 by_contra! h
 have en:s.m 0=s.M 1:=by simp[m]
 let Z':BiPoly L:=C (X:L[X])*X
 have sz:bcut Z' 1:=by simp[bcut,Z']
 have hh:=(s.h_j 1 Z' sz).down (show n+1≤ s.M 1 by omega)
 have f':=(s.f_j 1 Z' sz).down (show n+1≤ s.M 1+1-1 by omega)
 have ff:bcut (g.f.comp (C s.P+Z')) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left hh _)).mp f'
 unfold Z' at hh ff
 obtain ⟨r,e⟩:=xcut fit
 rw[e] at hh ff
 exact ex.elim (fun h=>h ((bcut.offset g.f r _).mp ff).ord)
  (fun h=>h ((bcut.offset g.h r _).mp hh).ord)
end Curve.Sect
end
section
lemma plain_root {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (P:L[X]) (f:P.eval 0=0):
  cut (p.eval P) n:=by
 obtain ⟨r,e⟩:=xcut f
 obtain ⟨q,hq⟩:=blow_divisible p _ h
 have v:=congrArg (fun u:BiPoly L=>u.eval r) hq
 simp only[blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact ⟨q.eval r,by rw[e];exact v⟩
lemma coef_ord {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (j:ℕ):cut (p.coeff j) (n-j):=
 X_pow_dvd_iff.mpr (fun k hk=>h k j (by omega))
namespace Curve
theorem h_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.h n):
  cut g.a (n-4)∧cut g.b (n-2)∧cut g.c n:=by
 refine ⟨?_,?_,?_⟩
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 4
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 2
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 0
theorem f_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.f n):
  cut g.u (n-4)∧cut g.v (n-2)∧cut g.w n:=by
 refine ⟨?_,?_,?_⟩
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 4
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 2
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 0
theorem head_low {g:Curve L} {n B:ℕ} (p:OrdinaryOrder g.f n) (h:OrdinaryOrder g.h n)
  (s:g.Sect B) (fit:s.P.eval 0=0):n≤ s.m 0:=by
 have r:n≤ s.r:=(cut_ord s.good).mp (plain_root h s.P fit)
 have c:=s.rc
 have P:cut s.P 1:=by rw[cut,pow_one];exact xcut fit
 obtain ⟨a,b,_⟩:=h_cuts h
 obtain ⟨u,v,_⟩:=f_cuts p
 have A:n-4≤ Sect.a g B:=a.toOrd (by omega)
 have B':n-2≤ Sect.b g B:=b.toOrd (by omega)
 have E:n-4≤ s.e:=(u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
 have D:n-2≤ s.d:=(v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
 rw[Sect.m,s.zero,Nat.sub_zero,Sect.M,ite_eq_right (by decide)]
 omega
theorem from_pair (p q:BiPoly L) (pc:p.natDegree≤5) (qc:q.natDegree=4)
  (he:∀j,j%2=1→ q.coeff j=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
  ∃g:Curve L,g.f=p∧g.h=q∧g.a≠0:=by
 let g:Curve L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩
 refine ⟨g,?_,?_,?_⟩
 ·unfold g f
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have f1:p.coeff 1=(q.coeff 0).derivative:=fe 0
  have f3:p.coeff 3=(q.coeff 2).derivative:=fe 1
  have f5:p.coeff 5=(q.coeff 4).derivative:=fe 2
  by_cases h5:j≤5
  ·interval_cases j<;>norm_num[f1,f3,f5]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree< j)]
  simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
   show j≠4 by omega,show j≠5 by omega]
 ·unfold g h
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j≤4
  ·interval_cases j<;>norm_num[he 1 (by decide),he 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< j)]
  split_ifs<;>first | omega | simp
 ·change q.coeff 4≠0
  rw[←qc];exact leadingCoeff_ne_zero.mpr (by intro z;simp[z] at qc)
end Curve
end
namespace Measure
variable (m:Measure L) (θ:Ext L)
def depth (m:Measure L) (θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma depth_hi:m.depth θ≤1:=by unfold depth;split_ifs<;>first |exact min_le_left _ _|exact le_rfl
lemma depth_lo:0≤ m.depth θ:=by unfold depth;split_ifs<;>first |exact le_min (by norm_num) (m.dist_nn _ _)|norm_num
lemma depth_pos (v:0< m.depth θ):m.low θ (m.depth θ):=by
 by_cases z:θ=0
 ·exact Or.inl z
 rw[depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
 right
 exact (min_le_right _ _).trans (max_le
  ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma depth_null (v:0< m.depth θ) (p:L[X]) (h:p.eval 0≠0):m.dist p θ≤0:=by
 by_contra! a
 let t:=min (m.dist p θ) (m.depth θ)
 have f:m.low (emb L p+θ) t:=by
  right;exact (min_le_left _ _).trans (max_le
   ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
 have p0:p≠0:=by intro z;simp[z] at h
 have n:emb L p≠0:=fun v=>p0 (injective (by rwa [map_zero]))
 have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at q
 have w:=(show 0< t from lt_min a v).trans_le (q.bound n)
 rw[m.pol p0] at w
 have z:0< rootMultiplicity 0 p:=by exact_mod_cast w
 have d:=(cut_ord p0).mpr z
 exact h (by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma depth_price {n:ℕ} (p:BiPoly L) (h:OrdinaryOrder p n) (v:0< m.depth θ):
  m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
 rw[eval_eq_sum_range]
 apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
 ·intro a b ha hb;exact ha.plus hb
 ·exact Or.inl rfl
 intro j hj
 rw[coeff_map]
 apply ((m.low_poly (coef_ord h j)).mul ((m.depth_pos θ v).pow j)).weaken
 have a:(n:ℝ)≤((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n≤ n-j+j by omega)
 have b:=mul_le_mul_of_nonneg_right a v.le
 have c:=mul_le_mul_of_nonneg_left (m.depth_hi θ) (show (0:ℝ)≤(n-j:ℕ) by positivity)
 linarith
end Measure
variable {g:Curve L} {m:Measure L} {B n:ℕ}
namespace Factors
variable (f:Factors g m)
theorem h_shadow [Infinite L] (hn:g.h≠0) (h:OrdinaryOrder g.h n):
  (n:ℝ)≤ f.V+∑i,m.depth (f.θ i):=by
 obtain ⟨p,hp,pn,hp'⟩:=m.avoid 0 1 g.h hn f.θ
 have d:cut p 1:=by simpa using hp
 have z:p.eval 0=0:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
 have a:(n:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp (plain_root h p z)
 rw[f.val p pn] at a
 apply a.trans
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro i _
 have hi:m.dist p (f.θ i)≤1:=by simpa using hp' i
 rw[Measure.depth]
 split_ifs with b
 ·exact hi
 refine le_min hi ?_
 have t:=m.dist_symm hp (f.θ i) (by rwa [map_zero,zero_add])
 rw[Nat.cast_one,min_eq_right hi] at t
 exact t
theorem f_shadow (p:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
  5*(n*m.depth (f.θ i))≤4*f.F i+5:=by
 by_cases z:0< m.depth (f.θ i)
 ·have c:=(m.depth_price _ _ p z).bound (f.fn i)
  have u:(n:ℝ)≤5:=by exact_mod_cast t
  have v:=mul_le_mul_of_nonneg_left (m.depth_hi (f.θ i)) (show (0:ℝ)≤ n by positivity)
  rw[F]
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
 have e:m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.depth_lo _)
 rw[e,mul_zero,mul_zero]
 linarith [f.F_nn i]
end Factors
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
def Empty (p:Forest g B):= ∀s:g.Sect B,s.P.eval 0≠0
theorem head_aug (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,s.m 0)+n≤ g.firstCap:=by
 obtain ⟨q,qn,hc,v,h⟩:=g.head_poly_plus p.hp
 have dvd:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro u
   exact ne ((p.row 0).inj hi hj (by simp[Sect.key0,u]))
  exact fun s _=>h s
 have x:X^n∣q:=by
  rcases v with v|v
  ·rw[v,residue,X_pow_dvd_iff]
   intro j hj
   rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
   exact pf 0 j (by omega)
  rw[v,residue,X_pow_dvd_iff]
  intro j hj
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  exact ph 0 j (by omega)
 have hc':IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
  apply IsCoprime.prod_left
  intro i _
  have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr (e i)))
  rw[C_0,sub_zero] at c
  exact c.pow
 have d:=(natDegree_le_of_dvd (hc'.mul_dvd dvd x) qn).trans hc
 rw[natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
  (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d
theorem aug_vert (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V≤4*f.V+1:=by
 have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)≤(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e pf ph
 rw[←Finset.sum_mul,←add_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.firstCap
 split_ifs with high
 ·norm_num
 have upper:f.V≤1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
theorem aug_one (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
  5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤4*f.F i+5:=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 exact f.f_shadow pf t i
theorem aug_total (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5):
  5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one f e pf t i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
include f in
theorem budget_empty [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.aug_total f e pf t
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith
 unfold E at H
 exact_mod_cast H
end Curve.Forest
namespace Curve
section
variable {g:Curve L}
theorem tangent_exact (p:OrdinaryOrder g.f 4) (q:OrdinaryOrder g.h 4)
  (ex:¬OrdinaryOrder g.f 5∨¬OrdinaryOrder g.h 5): ¬OrdinaryOrder (corrected g.f g.h) 6:=by
 intro o
 have F0:(g.f.coeff 0).coeff 4=0:=by
  have r:=o 5 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 2=0:=by
  have r:=o 3 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F4:(g.f.coeff 4).coeff 0=0:=by
  have r:=o 1 4 (by decide)
  have h:g.h.coeff 3=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 3=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
   show (3:L)+1=0 by rw[show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
 have F3:(g.f.coeff 3).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 5:=by
  intro i j ij
  by_cases v:i+j<4
  ·exact p i j v
  have s:i+j=4:=by omega
  have hv:j≤4:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact F1) | (have d:i=2:=by omega;rw[d];exact F2) | (have d:i=1:=by omega;rw[d];exact F3)
 have H:OrdinaryOrder g.h 5:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.Sect B)
theorem corrected_high (fit:s.P.eval 0=0):
  bcut ((corrected g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
 let Z':BiPoly L:=C (X:L[X])^2*X
 have sz:bcut Z' 2:=dvd_mul_right _ _
 have f':=s.f_j 2 Z' sz
 have h':=s.h_j 2 Z' sz
 have cx:bcut (C (X:L[X])) 1:=by simp[bcut]
 have yy:cut (s.P+X*s.P.derivative) 2:=by
  rw[cut,X_pow_dvd_iff]
  intro i hi
  interval_cases i
  ·simp[coeff_add,coeff_zero_eq_eval_zero,fit]
  ·rw[coeff_add,coeff_X_mul,coeff_derivative];simp[CharTwo.add_self_eq_zero]
 have e:=((cx.mul f').down (show s.M 2+2≤1+(s.M 2+2-1) by omega)).add (h'.mul (yy.lift.add sz))
 rw[corrected,add_comp,mul_comp,C_comp,mul_comp,X_comp]
 convert e using 1
 unfold Z'
 rw[map_add,map_mul]
 have ww:(2:BiPoly L)=0:=CharTwo.two_eq_zero
 linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X)) *ww
theorem slope_order (fit:s.P.eval 0=0) (first:s.m 0=4)
  {w:BiPoly L} (d:blow (corrected g.f g.h)=C (X:L[X])^5*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut fit
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=corrected_high s fit
  have n:s.M 2+2=5+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 4=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[←c];exact sectionTail_eq r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact child_fibre_power _ _ _ t.ord
end
section
structure Core (g:Curve L) (n:ℕ):Prop where
 pf:OrdinaryOrder g.f n
 ph:OrdinaryOrder g.h n
 ex:¬OrdinaryOrder g.f (n+1)∨¬OrdinaryOrder g.h (n+1)
 top:n≤5
namespace Core
variable {g:Curve L} {n B:ℕ} (a:Core g n)
include a in
theorem first (s:g.Sect B) (v:s.P.eval 0=0):s.m 0=n:=
 le_antisymm (s.head_exact v a.ex) (head_low a.pf a.ph s v)
include a in
theorem key_head (p:Forest g B) (h:[0]∈p.deck.keys):
  p.deck.wt [0]=10000*n:=by
 obtain ⟨j,s,hs,k⟩:=p.mem h
 have z:j=0:=by simpa using congrArg List.length k
 subst j
 have v:s.P.eval 0=0:=by simpa [Sect.key0] using k
 rw[←k,p.weight _ _ hs,a.first s v]
include a in
theorem head_mem (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
  [0]∈p.deck.keys:=by
 obtain ⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
 have b:0< B:=by
  have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
  rw[Sect.m,s.zero,Nat.sub_zero,zero_add] at l;omega
 exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
  Finset.mem_image.mpr ⟨t,mt,k.trans (by rw[s.key0,v])⟩⟩
theorem single (P:L[X]):keyMatches [0] P↔P.eval 0=0:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]
include a in
theorem head_count (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
  p.deck.count s.P+n≤ s.r+1:=by
 have add:10000*p.deck.count s.P+10000*n≤ p.deck.reward s.P+10000:=by
  rw[Deck.count,Deck.reward,Finset.mul_sum]
  have h:=a.head_mem p s v nz
  rw[←Finset.add_sum_erase _ _ h,←Finset.add_sum_erase _ (fun k=>
   if keyMatches k s.P then p.deck.wt k else 0) h,ite_eq_left ((single _).mpr v),
   ite_eq_left ((single _).mpr v),a.key_head p h]
  have low:(∑k∈p.deck.keys.erase [0],10000*(if keyMatches k s.P then 1 else 0)) ≤
    ∑k∈p.deck.keys.erase [0],if keyMatches k s.P then p.deck.wt k else 0:=by
   apply Finset.sum_le_sum
   intro k hk
   split_ifs
   ·obtain ⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase hk)
    rw[p.weight _ _ ht]
    have:=(p.row j).pos t ht;omega
   simp
  omega
 rw[p.reward s] at add;omega
end Core
end
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end UnitFourthJetMark49

section UnitFourthJetMint49
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
section
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
def extra51 (R A B:ℕ):ℕ:=(2*R+20-(20*B+10*A))/3
def profit51 (x:L) (R:ℕ) (a b:L[X]):ℕ :=
 if b=0 then 0 else extra51 R (a.rootMultiplicity x) (b.rootMultiplicity x)
def cash51 (x:L) (a b:L[X]) (R due:ℕ):ℕ :=
 (R-due)+(if due≤R then profit51 x R a b else 0)
theorem cash_mono51 {x:L} {a b:L[X]} {R due cost:ℕ} (h:cost≤due) :
  cash51 x a b R due ≤ cash51 x a b R cost:=by
 unfold cash51
 split_ifs<;>omega
theorem cash_base51 {x:L} {a b:L[X]} {R due:ℕ} :
  R-due ≤ cash51 x a b R due:=Nat.le_add_right _ _
theorem cash_cap51 {x:L} {a b:L[X]} {R due:ℕ} :
  cash51 x a b R due≤2*(R-due)+due+7∧(R<due → cash51 x a b R due=0):=by
 unfold cash51 profit51 extra51
 split_ifs<;>omega
def guarded51 (x:L) (a b:L[X]) (R due toll:ℕ):ℕ :=
 min (cash51 x a b R due) ((R-due)+4*(R-due+34-toll))
theorem guard_base51 {x:L} {a b:L[X]} {R due toll:ℕ} :
  R-due≤guarded51 x a b R due toll:=le_min cash_base51 (Nat.le_add_right _ _)
theorem guard_mono51 {x:L} {a b:L[X]} {R due toll cost:ℕ} (h:cost≤due) :
  guarded51 x a b R due toll ≤ cash51 x a b R cost :=
 (min_le_left _ _).trans (cash_mono51 h)
theorem guard_due51 {x:L} {a b:L[X]} {R due toll debit fee:ℕ}
  (d:debit≤toll) (f:fee+34≤due+debit) (e:fee≤R) :
  guarded51 x a b R due toll-debit+5*fee≤5*R:=by
 by_cases h:R<due
 ·rw[guarded51,(cash_cap51).2 h]
  omega
 unfold guarded51
 omega
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
section
theorem settle51 {R A B U:ℕ} (h:5*U≤4*R+25) (u:3*U≤2*R+4*B+2*A+11):
  5*U+extra51 R A B≤4*R+25:=by unfold extra51;omega
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
theorem fee51 (s:g.Sect B) (i:Fin 4):
  3*s.fee B (m.dist s.P (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
 linarith [s.fee_b pos.le,f.gain s i pos]
theorem cap51:f.V≤(g.a.rootMultiplicity 0:ℝ):=by
 apply f.cap.trans
 split_ifs<;>first |exact le_rfl|positivity
theorem root_le51 (i:Fin 4):
  3*(∑j∈Finset.range B,p.root m (f.θ i) j)≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee51 f t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
theorem total_roots51:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le51 f i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_price51:
  3*(∑j∈Finset.range B,p.price f j)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.total_roots51 f
 unfold Factors.F at u
 linarith [cap51 f]
include f in
theorem budget51 [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have old:=p.budget f
 unfold profit51
 split_ifs with bn
 ·simpa using old
 apply settle51 old
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[←hb]
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤3 by norm_num)).trans (p.total_price51 f)
 unfold E at h
 exact_mod_cast h
theorem aug_one51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2) (i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le51 f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(Sect.b g B:ℝ)+2:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total51 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤Sect.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one51 f e pf hn i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [cap51 f]
include f in
theorem budget_empty51 [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have old:=p.budget_empty f e hn pf ph t
 unfold profit51
 split_ifs with bn
 ·simpa using old
 apply settle51 old
 have hb:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[←hb]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have hc:=coef_ord ph 2
  have he:g.h.coeff 2=g.b:=by
   simp only[Curve.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
   norm_num
  rw[he] at hc
  have bnd:=(cut_ord bn).mp hc
  have u:=p.aug_total51 f e pf (by omega)
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 exact_mod_cast H
end Curve.Forest
namespace Curve
def Light54 (g:Curve L) (B O:ℕ):Prop:=
 ∀s:g.Sect B,s.r≤O∨s.r+Sect.b g B≤2*O∨s.d<O
def Fit54 (g:Curve L) (n B bon:ℕ):Prop:=
 bon≤profit51 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b ∨
 (Light54 g B 0∧n≤2∧bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0) ∨
 ∃O:ℕ,n≤O+1∧Light54 g B O ∧
 2*bon+20*O+15*g.a.rootMultiplicity 0≤3*(resultant g.f g.h 5 4).rootMultiplicity 0+20+(if 1<g.a.rootMultiplicity 0 then 10 else 0)
namespace Forest
variable {g:Curve L} {m:Measure L} {B n bon O:ℕ} (p:Forest g B) (f:Factors g m)
variable (lit:Light54 g B O)
include lit
omit lit in
theorem nothing60 (s:Light54 g B 0) :
  (∑j∈Finset.range B,∑t∈p.S j,(t.m j)^2)=0:=by
 apply Finset.sum_eq_zero
 intro j _
 apply Finset.sum_eq_zero
 intro t _
 have h:=s t
 have a:=t.leR (j+1)
 have v:t.m j=0:=by unfold Sect.m;omega
 rw[v];decide
theorem fee54 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
 have v:=f.gain s i pos
 rcases lit s with h|h|h
 ·linarith [s.fee_r pos.le,Nat.cast_le (α:=ℝ) |>.mpr h]
 ·have k:(s.r:ℝ)+(Sect.b g B:ℝ)≤2*(O:ℝ):=by exact_mod_cast h
  linarith [s.fee_r pos.le,s.fee_b pos.le]
 ·have k:(s.d:ℝ)+1≤(O:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
  linarith [s.fee_d pos.le]
theorem root_le54 (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)≤f.F i+((O:ℝ)+1):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee54 f lit t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
theorem aug_one54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1) (i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤f.F i+((O:ℝ)+1):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le54 f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)≤(O:ℝ)+1:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast hn)
 have c:=(m.depth_price _ _ pf h).bound (f.fn i)
 unfold Factors.F
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
theorem aug_total54 (e:p.Empty) (pf:OrdinaryOrder g.f n) (hn:n≤O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one54 f lit e pf hn i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith [cap51 f]
/- A leading coefficient vanishing twice leaves at most four
   initial directions. Only the other cases use the extra unit. -/
def headSlack64 (g:Curve L):ℕ:=if 1<g.a.rootMultiplicity 0 then 0 else 1
include f
omit lit in
theorem first64 :
  (∑t∈p.S 0,(t.m 0:ℝ)*f.V)≤4*f.V+(headSlack64 g:ℝ):=by
 unfold headSlack64
 split_ifs with high
 ·have h:(∑t∈p.S 0,(t.m 0:ℝ))≤(g.firstCap:ℝ):=by
   exact_mod_cast Curve.Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  rw[←Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.firstCap,high]
 simpa using f.plusV p.hp (p.S 0) (p.row 0).inj
omit lit in
theorem aug64 (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V≤4*f.V+(headSlack64 g:ℝ):=by
 unfold headSlack64
 split_ifs with high
 ·have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)≤(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e pf ph
  rw[←Finset.sum_mul,←add_mul]
  apply (mul_le_mul_of_nonneg_right h f.zero).trans
  simp [Curve.firstCap,high]
 simpa using p.aug_vert f e pf ph
omit lit in
theorem budget54 [Infinite L] (fit:Fit54 g n B bon) :
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 ·have:=p.budget51 f; omega
 ·rw[p.nothing60 a];omega
 have total:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw[Finset.sum_comm]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le54 f lit i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+4+2*(headSlack64 g:ℝ):=by
  have z:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at z
  rw[f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+(headSlack64 g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact p.first64 f
   linarith [f.zero,Nat.cast_nonneg (α:=ℝ) (headSlack64 g)]
  unfold Factors.F at total
  linarith [cap51 f]
 unfold E at H
 have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+4+2*headSlack64 g:=by exact_mod_cast H
 unfold headSlack64 at bound
 split_ifs at bound cost<;>omega
omit lit in
theorem budget_empty54 [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5) (fit:Fit54 g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 ·have:=p.budget_empty51 f e hn pf ph t; omega
 ·rw[p.nothing60 a];have :=Nat.pow_le_pow_left b 2;omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+4+2*(headSlack64 g:ℝ):=by
  have d:=p.aug64 f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+(headSlack64 g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.aug_total54 f lit e pf no
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith [cap51 f]
 unfold E at H
 have bound:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*g.a.rootMultiplicity 0+4+2*headSlack64 g:=by exact_mod_cast H
 unfold headSlack64 at bound
 split_ifs at bound cost<;>omega
end Forest
end Curve
theorem raw51 [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (fit:Curve.Fit54 g 0 B bon):
  ∃d:Deck L,5*d.cost+10000^2*bon≤10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,mul_left_comm,←Nat.mul_add]
 exact Nat.mul_le_mul_left _ (p.budget54 f fit)
end
section
def creditD53 (x:L) (R:ℕ) (a b v:L[X]):ℕ :=
 if 25≤R∧v≠0∧v.rootMultiplicity x+2≤b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
theorem creditDcap53 (x:L) (R:ℕ) (a b v:L[X]):creditD53 x R a b v≤5*R:=by
 unfold creditD53
 split<;>omega
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
variable (vn:g.v≠0) (high:g.v.rootMultiplicity 0+2≤g.b.rootMultiplicity 0)
include vn high
theorem priceD53 (s:g.Sect B):s.d≤g.v.rootMultiplicity 0:=by
 let j:=g.v.rootMultiplicity 0
 have good:¬X^(j+1)∣g.v:=by
  simpa only [map_zero,sub_zero] using (rootMultiplicity_le_iff vn 0 j).mp le_rfl
 have h:X^(j+2)∣g.b*s.P:=by
  apply dvd_mul_of_dvd_left
  simpa only [map_zero,sub_zero] using (pow_dvd_pow (X-C (0:L)) high).trans (pow_rootMultiplicity_dvd g.b 0)
 have hd:X^(j+1)∣(g.b*s.P).derivative:=by
  obtain ⟨q,eq⟩:=h
  rw[eq,derivative_mul,derivative_pow,derivative_X,mul_one]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have nd:¬X^(j+1)∣g.D s.P:=by
  intro a
  apply good
  simpa only [D,add_sub_cancel_right] using dvd_sub a hd
 have dn:g.D s.P≠0:=fun z=>nd (by rw[z];exact dvd_zero _)
 rw[Sect.d,ordB,ite_eq_right dn]
 apply (rootMultiplicity_le_iff dn 0 j).mpr
 simpa only [map_zero,sub_zero] using nd
theorem feeD53 (s:g.Sect B) (i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))≤f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
 have h:(s.d:ℝ)≤g.v.rootMultiplicity 0:=by exact_mod_cast priceD53 vn high s
 linarith [s.fee_d pos.le,f.gain s i pos]
theorem rootD53 (i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)≤f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (feeD53 f vn high t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
theorem totalD53:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw[Finset.sum_comm]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.rootD53 f vn high i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
theorem total_priceD53:
  2*(∑j∈Finset.range B,p.price f j)≤((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.totalD53 f vn high
 unfold Factors.F at u
 linarith [cap51 f]
omit vn high in
include f in
theorem budgetD53 [Infinite L] (big:25≤(resultant g.f g.h 5 4).rootMultiplicity 0):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+creditD53 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v≤
   5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 unfold creditD53
 split
 ·next valid =>
  have ht:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤2 by norm_num)).trans
   (p.total_priceD53 f valid.2.1 valid.2.2)
  unfold E at ht
  have h:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤(resultant g.f g.h 5 4).rootMultiplicity 0+
    4*g.v.rootMultiplicity 0+3*g.a.rootMultiplicity 0+10:=by exact_mod_cast ht
  have:=p.budget f
  omega
 have:=p.budget f
 omega
end Curve.Forest
theorem rawD53 [Infinite L] (g:Curve L) (hp:g.Prim) (B:ℕ)
  (an:g.a≠0) (rn:resultant g.f g.h 5 4≠0) (big:25≤(resultant g.f g.h 5 4).rootMultiplicity 0):
  ∃d:Deck L,d.cost+20000000*creditD53 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v≤
    10000^2*(resultant g.f g.h 5 4).rootMultiplicity 0 ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r∧d.count s.P≤ s.r:=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 let p:=g.plant B hp
 refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,show (10000:ℕ)^2=20000000*5 from by decide]
 have:=p.budgetD53 f big
 omega
end
namespace Curve
section
variable {g:Curve L} {n B:ℕ} (a:Core g n) (p:Forest g B)
def mark (p:Forest g B) (n w:ℕ):ℕ:=if [0]∈p.deck.keys then w else 10000*n+w
def singleton (L:Type) [Field L] (v:ℕ) (h:10000≤ v∧5∣v):Deck L:=
 ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
private theorem mark_ok (p:Forest g B) (n w:ℕ) (hw:10000≤ w∧5∣w):10000≤ mark p n w∧5∣mark p n w:=by
 unfold mark
 split_ifs
 ·exact hw
 ·exact ⟨by omega,dvd_add ⟨2000*n,by ring⟩ hw.2⟩
def boost (p:Forest g B) (n w:ℕ) (hw:10000≤ w∧5∣w):Deck L:=
 p.deck.overlay (singleton L (mark p n w) (mark_ok p n w hw))
variable (w:ℕ) (hw:10000≤ w∧5∣w)
theorem boost_key:[0]∈(boost p n w hw).keys:=
 Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
include a in
theorem boost_wt:(boost p n w hw).wt [0]=10000*n+w:=by
 by_cases z:[0]∈p.deck.keys
 ·simp[boost,Deck.overlay,singleton,mark,z,a.key_head p z]
 simp[boost,Deck.overlay,singleton,mark,z]
theorem boost_higher (z:L) (v:[0,z]∈(boost p n w hw).keys):
  [0,z]∈p.deck.keys∧(boost p n w hw).wt [0,z]=p.deck.wt [0,z]:=by
 have h:[0,z]∈p.deck.keys:=by simpa [boost,Deck.overlay,singleton] using v
 exact ⟨h,by simp[boost,Deck.overlay,singleton,h]⟩
include a in
theorem boost_earn (s:g.Sect B):
  (boost p n w hw).reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) ∧
  (boost p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)≤
   s.r+(if s.P.eval 0=0 then 1 else 0):=by
 have k:=p.count s
 constructor
 ·rw[boost,Deck.overlay_reward,p.reward]
  simp only[singleton,Deck.reward,Finset.sum_singleton,Core.single]
  split_ifs with z
  ·by_cases h:0< n
   ·rw[mark,ite_eq_left (a.head_mem p s z h)]
   unfold mark;split_ifs<;> omega
  rfl
 by_cases v:s.P.eval 0=0
 ·by_cases h:0< n
  ·have eq:(boost p n w hw).keys=p.deck.keys:=by
    simp[boost,Deck.overlay,singleton,a.head_mem p s v h]
   rw[Deck.count,eq,ite_eq_left v,ite_eq_left v]
   exact a.head_count p s v h
  have q:=Deck.overlay_count p.deck (singleton L (mark p n w) (mark_ok p n w hw)) s.P
  simp only[singleton,Deck.count,Finset.sum_singleton,Core.single] at q
  rw[boost,ite_eq_left v,ite_eq_left v]
  simp only[Deck.count,singleton]
  rw[Deck.count] at k
  rw[ite_eq_left v] at q
  omega
 apply le_trans (Nat.add_le_add_right (Deck.overlay_count _ _ _) _)
 simp only[singleton,Deck.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero]
 exact k
include a in
theorem boost_cost [Infinite L] (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (permit:Fit54 g n B bon):
  5*(boost p n w hw).cost+10000^2*bon ≤
   10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)):=by
 rw[boost,Deck.overlay_cost,p.cost]
 have z:=p.budget54 f permit
 simp only[singleton,Deck.cost,Finset.sum_singleton]
 by_cases h:[0]∈p.deck.keys
 ·rw[ite_eq_left h,a.key_head p h,mark,ite_eq_left h]
  linarith
 rw[ite_eq_right h,mark,ite_eq_right h]
 by_cases b:n=0
 ·rw[b];simp;linarith
 have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
 linarith [p.budget_empty54 f e hn a.pf a.ph a.top permit]
end
section
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem slope_poly:
  ∃q:L[X],q≠0∧q.natDegree≤5 ∧
   ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 5:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=blow_divisible _ _ t
 have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact a.pf a.ph a.ex) h
 exact ⟨_,n,reduced_degree_le _ _ _ h,fun s v=>slope_order s v (a.first s v) h⟩
def twig (U:Finset L):Deck L:=⟨U.image (fun z=>[0,z]),fun _=>10000,by
  intro k hk
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
  simp,fun _ _=>⟨by decide,by decide⟩⟩
theorem twig_eq (P:L[X]) (U:Finset L):
  (twig U).reward P=(if P.eval 0=0∧P.coeff 1∈U then 10000 else 0) ∧
  (twig U).count P=(if P.eval 0=0∧P.coeff 1∈U then 1 else 0):=by
 have H (z:L):keyMatches [0,z] P↔P.eval 0=0∧P.coeff 1=z:=by
  rw[matches_cons]
  simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
  simp[eq_comm]
 have F:(twig U).keys.filter (fun k=>keyMatches k P)=if P.eval 0=0∧P.coeff 1∈U then
  {[0,P.coeff 1]} else ∅:=by
  ext k
  rw[Finset.mem_filter]
  constructor
  ·rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain ⟨eq,rfl⟩:=(H _).mp matchk
   rw[ite_eq_left ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  ·split_ifs with h
   ·intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   simp
 rw[Deck.reward,Deck.count,←Finset.sum_filter,F,←Finset.sum_filter,F]
 split_ifs<;>simp[twig]
theorem twig_cost (d:Deck L) (U:Finset L) (w:L→ℕ)
  (e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=10000*w z)
  (b:(∑z∈U,(w z+1))≤5):
  (d.overlay (twig U)).cost≤ d.cost+10000^2*9:=by
 have inj:Function.Injective (fun z:L=>[0,z]):=by simp[Function.Injective]
 have first:(twig U).cost=U.card*10000^2:=by
  simp only[Deck.cost,twig]
  rw[Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul]
 have cross:(∑k∈(twig U).keys,if k∈d.keys then d.wt k*(twig U).wt k else 0)=
  10000^2*∑z∈U,w z:=by
  rw[twig,Finset.sum_image inj.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have h:=e z hz
  change (if [0,z]∈d.keys then d.wt [0,z]*10000 else 0)=_
  split_ifs at *<;>omega
 rw[Deck.overlay_cost,first,cross]
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
 by_cases z:U=∅
 ·simp[z]
 have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
 omega
variable (p:Forest g B)
include a in
theorem slope_add (d:Deck L) (same:∀z:L,[0,z]∈d.keys→
  [0,z]∈p.deck.keys∧d.wt [0,z]=p.deck.wt [0,z]):
  ∃U:Finset L,(∀s:g.Sect B,s.P.eval 0=0→ s.P.coeff 1∈U) ∧
   (d.overlay (twig U)).cost≤ d.cost+10000^2*9:=by
 obtain ⟨q,qn,hq,h⟩:=slope_poly (B:=B) a
 let U:=q.roots.toFinset
 let w:L→ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
 have dvd (z:L) (v:z∈U):(X-C z)^(w z+1)∣q:=by
  unfold w
  split_ifs with j
  ·obtain ⟨l,s,hs,k⟩:=p.mem (same z j).1
   have u:l=1:=by simpa using congrArg List.length k
   subst l
   rw[←k,p.units_eval _ _ hs]
   have m:s.P.eval 0=0∧s.P.coeff 1=z:=by
    simpa [Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
   rw[←m.2]
   exact h s m.1
  rw[zero_add,pow_one,dvd_iff_isRoot]
  exact (mem_roots qn).mp (Multiset.mem_toFinset.mp v)
 have pd:(∏z∈U,(X-C z)^(w z+1))∣q:=by
  apply Finset.prod_dvd_of_coprime _ dvd
  intro i _ j _ ne
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
 have cap:=(natDegree_le_of_dvd pd qn).trans hq
 rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at cap
 refine ⟨U,?_,twig_cost d U w ?_ cap⟩
 ·intro s e
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots qn,←dvd_iff_isRoot]
  exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
 intro z _
 unfold w
 split_ifs with v
 ·rw[(same z v).2];rfl
 simp
end
section
variable {g:Curve L}
theorem tangent_exact60 (p:OrdinaryOrder g.f 2) (q:OrdinaryOrder g.h 2)
  (ex:¬OrdinaryOrder g.f 3∨¬OrdinaryOrder g.h 3): ¬OrdinaryOrder (corrected g.f g.h) 4:=by
 intro o
 have F0:(g.f.coeff 0).coeff 2=0:=by
  have r:=o 3 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 0=0:=by
  have r:=o 1 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 3:=by
  intro i j ij
  by_cases v:i+j<2
  ·exact p i j v
  have s:i+j=2:=by omega
  have hv:j≤2:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=1:=by omega;rw[d];exact F1)
 have H:OrdinaryOrder g.h 3:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.Sect B)
theorem slope_order60 (fit:s.P.eval 0=0) (first:s.m 0=2)
  {w:BiPoly L} (d:blow (corrected g.f g.h)=C (X:L[X])^3*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut fit
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=corrected_high s fit
  have n:s.M 2+2=3+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 2=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[←c];exact sectionTail_eq r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact child_fibre_power _ _ _ t.ord
variable (a:Core g 2)
include a in
theorem slopeSpecial60:
  ∃q:L[X],q≠0∧q.natDegree≤3 ∧
   ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 3:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=blow_divisible _ _ t
 have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact60 a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>slope_order60 s v (a.first s v) h⟩
 exact reduced_degree_le _ _ _ h
include a in
theorem slopeSum60 (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))≤3:=by
  obtain ⟨q,qn,hq,dvd⟩:=slopeSpecial60 (B:=B) a
  have one (s t:g.Sect B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have cap:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap
end
end Curve
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B n:ℕ} (a:Core g n) (p:Forest g B) (w:ℕ) (hw:10000≤ w∧5∣w)
  (m:Measure L) (f:Factors g m) [Infinite L]
def Ink (g:Curve L) (n B w bon:ℕ):Prop:=
 ∃d:Deck L,5*d.cost+10000^2*bon≤
  10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)) ∧
  [0]∈d.keys∧d.wt [0]=10000*n+w ∧
  ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) ∧
   d.count s.P+(if s.P.eval 0=0 then n else 0)≤ s.r+(if s.P.eval 0=0 then 1 else 0)
include a p hw f in
theorem ink (hn:g.h≠0) {bon:ℕ} (permit:Fit54 g n B bon):Ink g n B w bon:=
 ⟨boost p n w hw,boost_cost a p w hw hn m f permit,boost_key p w hw,boost_wt a p w hw,boost_earn a p w hw⟩
theorem ink4 (t:Core g 4) (hp:g.Prim) (B:ℕ) (hn:g.h≠0) (m:Measure L) (f:Factors g m) {bon:ℕ} (permit:Fit54 g 4 B bon):
  ∃d:Deck L,5*d.cost+10000^2*bon≤10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
   5*(30500^2+2*(10000*4*30500))+5*(10000^2*9) ∧
   [0]∈d.keys∧d.wt [0]=70500 ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then 40500 else 0) ∧
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r:=by
 let p:=g.plant B hp
 let d:=boost p 4 30500 ⟨by decide,by decide⟩
 obtain ⟨U,cover,c⟩:=slope_add t p d (fun z hz=>boost_higher p _ _ z hz)
 have old:[0]∈d.keys:=boost_key p _ _
 have val:d.wt [0]=70500:=boost_wt t p _ _
 refine ⟨d.overlay (twig U),?_,Finset.mem_union.mpr (Or.inl old),?_,?_⟩
 ·have u:=boost_cost t p 30500 (by decide) hn m f permit
  unfold d at c ⊢
  omega
 ·simp[Deck.overlay,old,val,twig]
 intro s
 have b:=boost_earn t p 30500 (by decide) s
 change d.reward _=_∧d.count _+_≤_ at b
 have k:=Deck.overlay_count d (twig U) s.P
 rw[Deck.overlay_reward,b.1,(twig_eq s.P U).1]
 rw[(twig_eq s.P U).2] at k
 by_cases v:s.P.eval 0=0
 ·simp only[v,true_and,cover s v,ite_true] at b k ⊢
  omega
 simp[v] at b k ⊢
 exact k.trans b.2
end Curve
def Rate (d:Deck L) (n r e:ℕ):Prop:=
 5*(d.cost+3050000000*(if n=0 then 1 else 0)+1420000000*(if n=1∨n=2 then 1 else 0))+10000^2*e ≤
 10000^2*(4*r+45+21*(if n≤2 then 1 else 0))+5*(3870250000+3229750000*(if n=5 then 1 else 0))
theorem inkN0 {e:ℕ} (d:Deck L) (n r:ℕ) (nn:n≤3)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(40500^2+2*(10000*n*40500))):Rate d n r e:=by
 interval_cases n<;>norm_num[Rate] at *<;>omega
theorem inkN4_eq (b q y r:ℕ) (v:q^2+8*b*q+5*b^2=y):
  b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
  b^2*(4*r+45)+5*y:=by rw[←v];ring
theorem inkN4 {e:ℕ} (d:Deck L) (r:ℕ)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)):
  Rate d 4 r e:=by
 simp only[Rate,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1∨4=2) by decide,show ¬(4:ℕ)≤2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 rw[ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
 exact (inkN4_eq 10000 30500 3870250000 r (by decide)).le
theorem inkN5 {e:ℕ} (d:Deck L) (r:ℕ)
  (b:5*d.cost+10000^2*e≤10000^2*(4*r+25)+5*(50000^2+2*(10000*5*50000))):
  Rate d 5 r e:=by
 simp only[Rate,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1∨5=2) by decide,show ¬(5:ℕ)≤2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 apply le_of_eq
 norm_num
 ring
theorem inkT (n t r:ℕ) (v:Prop) [Decidable v] (l:n≤3∨n=5)
  (b:t+(if v then n else 0)≤ r+(if v then 1 else 0)):
  t+(if v then 2 else 0)≤ r+(if n≤2 then 4 else 0):=by
 split_ifs at *<;> omega
theorem Curve.mint [Infinite L] (g:Curve L) (n B:ℕ) (a:g.Core n) (hp:g.Prim) (an:g.a≠0)
  (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (permit:Curve.Fit54 g n B bon):
  ∃d:Deck L,Rate d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (bon) ∧
   (3≤ n→ n≤4→ [0]∈d.keys∧d.wt [0]=70500) ∧
   (n=5→ [0]∈d.keys∧d.wt [0]=100000) ∧
   (1≤ n→ n≤2→ [0]∈d.keys∧20250≤d.wt [0]) ∧
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else 40500) else 0) ∧
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)≤ s.r+(if n≤2 then 4 else 0):=by
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨f⟩:=factors_exists g m mz an rn
 have hn:g.h≠0:=by intro z;apply rn;rw[z,resultant_zero_right];simp
 let p:=g.plant B hp
 by_cases e:n=4
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink4 a hp B hn m f permit
  refine ⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)≤2) h),?_⟩
  ·exact inkN4 d _ c
  intro s
  simpa using j s
 by_cases h:n=5
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f hn permit
  refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)≤4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)≤2) l),?_⟩
  ·exact inkN5 d _ c
  intro s
  obtain ⟨v,u⟩:=j s
  exact ⟨v,inkT 5 _ _ _ (Or.inr rfl) u⟩
 obtain ⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f hn permit
 have top:=a.top
 refine ⟨d,?_,?_,fun hn5=>False.elim (h hn5),fun _ _=>⟨k,by omega⟩,?_⟩
 ·exact inkN0 d n _ (by omega) c
 ·intro l hi
  have e:n=3:=by omega
  rw[e] at w
  exact ⟨k,w⟩
 intro s
 obtain ⟨v,u⟩:=j s
 rw[ite_eq_right h]
 exact ⟨v,inkT _ _ _ _ (Or.inl (by omega)) u⟩
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end UnitFourthJetMint49
end Batch68FourthJetMint49
