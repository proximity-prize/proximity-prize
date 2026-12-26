import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ShiftBound71
open Polynomial B6401ContactKerD B6401ResLineOrd
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 175000
variable {K:Type} [Field K] [CharP K 2]



/-- Every additional ordinate degree costs two spatial orders. -/
def Bound (p:(BiPoly (Polynomial K))) (d:ℕ):Prop:=∀ j:ℕ,(X:(Polynomial K)[X])^(2*(j-d)) ∣ p.coeff j

variable {p q : Polynomial (Polynomial (Polynomial K))} {d e:ℕ}
theorem Bound.mono (h:Bound p d) (le:d≤e):Bound p e:=by
 intro i
 exact dvd_trans (pow_dvd_pow _ (by omega:2*(i-e)≤2*(i-d))) (h i)
theorem simple (h:p.natDegree≤d):Bound p d:=by
 intro i
 by_cases le:i≤d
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
 rw[←pow_add] at a
 exact dvd_trans (pow_dvd_pow _ (by omega)) a
theorem Bound.power (h:Bound p d) (i:ℕ):Bound (p^i) (d*i):=by
 induction i with
 | zero=>rw[pow_zero];apply simple;simp
 | succ i ih=>rw[pow_succ,Nat.mul_succ];exact ih.product h
theorem Bound.sum {ι:Type} {S:Finset ι} {p:ι→(BiPoly (Polynomial K))} (h:∀ i∈S,Bound (p i) d):
    Bound (∑i∈S,p i) d:=by
 intro j
 rw[finset_sum_coeff]
 exact Finset.dvd_sum fun i hi=>h i hi j

theorem cap (x:K) (y:(Polynomial K)) (h:p.natDegree≤d):Bound (lineShiftHom x y p) d:=by
 apply simple
 unfold lineShiftHom
 simp only[RingHom.coe_comp,Function.comp_apply,coe_mapRingHom,coe_compRingHom]
 exact natDegree_map_le.trans (natDegree_comp_le.trans (by simpa using h))

theorem drop (x:K) (y:(Polynomial K)) (h:p.natDegree≤d+1)
 (top:(X:(Polynomial K)[X])^2 ∣ (p.coeff (d+1)).comp (X+C (C x))):
 Bound (lineShiftHom x y p) d:=by
 classical
 rw[p.as_sum_range' (d+2) (by omega),map_sum]
 apply Bound.sum
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,lineShiftHom_C,lineShiftHom_X]
 rw[Finset.mem_range] at hi
 let Q:(BiPoly (Polynomial K)):=(X+C (C y))^i
 have bd:Q.natDegree ≤ i:=natDegree_pow_le.trans (by simp)
 intro j
 rw[coeff_C_mul]
 by_cases l:j≤d
 ·simp[Nat.sub_eq_zero_of_le l]
 by_cases m:j ≤ i
 ·have e:i=d+1:=by omega
  subst i
  rw[show 2*(j-d)=2 by omega]
  exact dvd_mul_of_dvd_left top _
 change _ ∣ _*Q.coeff j
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree<j),mul_zero]
 exact dvd_zero _

theorem high (x:K) (y:(Polynomial K)) (F G:ContactPoly (Polynomial K)) (s J:ℕ)
 (a:Bound (lineShiftHom x y (F.coeff 0)) 4)
 (b:Bound (lineShiftHom x y (F.coeff 1)) 3)
 (hg:∀ j≤s,G.coeff j≠0 → (G.coeff j).natDegree+j≤J) :
 Bound (lineShiftHom x y (resultant F G 1 s)) (J+3*s):=by
 rw[resultant_deg1_char2,map_sum]
 apply Bound.sum
 intro i hi
 rw[map_mul,map_mul,map_pow,map_pow]
 rw[Finset.mem_range] at hi
 by_cases z:G.coeff i=0
 ·rw[z,map_zero,zero_mul,zero_mul];apply simple;simp
 have v:=hg i (by omega) z
 exact (((cap x y (le_refl (G.coeff i).natDegree)).product (a.power i)).product
  (b.power (s-i))).mono (by omega)

theorem upper_zero {p:(BiPoly (Polynomial K))} {J s i j:ℕ} (h:Bound p (J+3*s)) (hi:J+3*s+i<j):
    (p.coeff j).coeff (2*i)=0:=by
 have v:=h j
 rw[X_pow_dvd_iff] at v
 exact v (2*i) (by omega)
end ProximityPrize.SubmissionBinaryLower.ShiftBound71

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ShiftBound71
open Polynomial B6401ContactKerD B6401ResLineOrd
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 250000
variable {K:Type} [Field K] [CharP K 2]

theorem double_at {R:Type} [CommRing R] (v:R[X]) (z:R)
 (h:v.eval z=0) (d:v.derivative.eval z=0):
 X^2 ∣ v.comp (X+C z):=by
 let p:=v.comp (X+C z)
 have q:p.eval 0=0:=by simp[p,eval_comp,h]
 have t:p.derivative.eval 0=0:=by simp[p,derivative_comp,eval_comp,d]
 obtain ⟨a,ha⟩:X∣p:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact q
 change _ ∣ p
 rw[ha,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at t
 rw[ha,sq]
 exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact t)

theorem leading_bounds (F:ContactPoly (Polynomial K)) (x:K) (y:Polynomial K)
 (ha:(F.coeff 0).natDegree≤5) (hb:(F.coeff 1).natDegree≤4)
 (inv:contactDeriv F=0)
 (z5:((F.coeff 0).coeff 5).eval (C x)=0)
 (z4:((F.coeff 1).coeff 4).eval (C x)=0):
 Bound (lineShiftHom x y (F.coeff 0)) 4 ∧ Bound (lineShiftHom x y (F.coeff 1)) 3:=by
 have va:dXBi (F.coeff 0)=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 0) inv
 have vb:dXBi (F.coeff 1)+(F.coeff 0).derivative=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 1) inv
 constructor
 ·apply drop x y ha
  apply double_at _ _ z5
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 5) va
  simp only[coeff_dXBi,coeff_zero] at e
  rw[e,eval_zero]
 ·apply drop x y hb
  apply double_at _ _ z4
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 4) vb
  simp only[coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at e
  have g:=congrArg (fun p:(Polynomial K)[X]=>p.eval (C x)) e
  simp only[eval_add,eval_mul,eval_zero,show 4+1=5 by rfl,z5,zero_mul,mul_zero,add_zero] at g
  exact g
end ProximityPrize.SubmissionBinaryLower.ShiftBound71

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ShiftBound71
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open P64Found P64LineOrder B6402RegularSystem
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 450000
variable {K:Type} [Field K] [CharP K 2]
def first71 (m s i:ℕ):=2*m+s-2*i
abbrev OneSlice (m s b J:ℕ):=Σ i:Fin b,Fin (J+3*s+i-first71 m s i+1)
abbrev OneTests (m s b J cap:ℕ):=OneSlice m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def one_tests (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (m b J cap : ℕ) : Global K w W s q T →ₗ[K] (OneTests m s b J cap → K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (first71 m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r; simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r; simp only[phi_smul,c3_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem one_zero (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (hw:0< w) (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (u:Global K w W s q T)
  (hu:one_tests F x y m b J (T+s*H) u=0)
  (i j:ℕ) (hi:i< b) (low:2*m+s≤2*i+j) (high:j≤ J+3*s+i) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have hlow:first71 m s i≤ j:=by unfold first71; omega
 have hj:j-first71 m s i<J+3*s+i-first71 m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 ·have hz:=congrFun hu (⟨⟨⟨i,hi⟩,⟨j-first71 m s i,hj⟩⟩,⟨l,hl⟩⟩:OneTests m s b J (T+s*H))
  change (((phi F x y u).coeff (first71 m s i+(j-first71 m s i))).coeff (2*i)).coeff l=0 at hz
  simpa only [Nat.add_sub_of_le hlow,coeff_zero] using hz
 ·rw[coeff_zero]
  by_contra hn
  have hr:=resultant_weight F (source q T u) q H T s hf (source_bounds hw u).2.2.2
  have hwgt:=P64C6Weights.lineShift_weight _ x y q (T+s*H) hr hy (2*i) j l hn
  simp only[zero_mul,zero_add,one_mul] at hwgt
  omega

theorem count (m s b J cap:ℕ) (hm:2*m≤J+2*s) (hb:b≤m):
 Fintype.card (OneTests m s b J cap)=(b*(J+2*s-2*m+1)+3*(b*(b-1)/2))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 simp only [Fintype.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+3*s+i-first71 m s i+1)]
 rw [Finset.sum_congr rfl (g:=fun i=>J+2*s-2*m+1+3*i) (by
  intro i hi
  rw[Finset.mem_range] at hi
  unfold first71
  omega)]
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,←Finset.mul_sum,Finset.sum_range_id]

theorem tested (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (hw:0<w) (hy:y.natDegree≤q) (hf:mixed q F≤H) (u:Global K w W s q T)
  (hu:one_tests F x y m b J (T+s*H) u=0)
  (ha:(F.coeff 0).natDegree≤5) (hb:(F.coeff 1).natDegree≤4)
  (inv:contactDeriv F=0)
  (z5:((F.coeff 0).coeff 5).eval (C x)=0)
  (z4:((F.coeff 1).coeff 4).eval (C x)=0)
  (hg:∀ j≤s,(source q T u).coeff j≠0 → ((source q T u).coeff j).natDegree+j≤J)
  (i j:ℕ) (hi:i<b) (low:2*m+s≤2*i+j):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 by_cases small:j≤J+3*s+i
 ·exact one_zero F x y m b J H hw hy hf u hu i j hi low small
 obtain ⟨h1,h2⟩:=leading_bounds F x y ha hb inv z5 z4
 exact upper_zero (high x y F (source q T u) s J h1 h2 hg) (by omega)
end ProximityPrize.SubmissionBinaryLower.ShiftBound71

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.HybridMiss71
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402FibreSlice B6402PrimarySystem B6402MixedDegree B6402LocalInput
open B6402ExceptionalSystem B6402ExceptionalSupport P64LineOrder
open B6402MissedFibres B6402RegularWitness
open scoped BigOperators
set_option maxHeartbeats 480000
variable {K:Type} [Field K] [CharP K 2]
noncomputable def markCoeff (F:ContactPoly (Polynomial K)) (x:K) (k:ℕ):=
 ((F.coeff 1).coeff (2*k)).eval (C x)
theorem one {w WF:ℕ} (hw:0< w) (x:K) (y:K[X]) (fc:KerDIdx w WF 1→K[X])
  (F:ContactPoly (Polynomial K)) (he:F=∑ e,cC (fc e)*kerDBasisPoly e.1)
  (hord:twOrdGE (localized x y fc) 1) (slope:F.natDegree=1) (dF:contactDeriv F=0)
  (hd4:(F.coeff 1).natDegree≤4) (cut:quartic F x=0):
  let p:=ordinateHom x y (F.coeff 1)
  p=monomial 2 (markCoeff F x 1):=by
 intro p
 have hf2:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have dz:dXBi (0:BiPoly (Polynomial K))=0:=by apply Polynomial.ext;intro j;simp[coeff_dXBi]
 have hf1:(F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K)=> g.coeff 2) dF
  simpa [coeff_contactDeriv,hf2,dz] using h
 have dp:p.derivative=0:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
  rw[←taylor_derivative,derivative_map,hf1,Polynomial.map_zero,map_zero]
 have h3:p.coeff 3=0:=by
  have hz:=congrArg (fun h:Polynomial (Polynomial K)=> h.coeff 2) dp
  have three:(3:Polynomial K)=1:=by
   have two:(2:Polynomial K)=0:=CharTwo.two_eq_zero
   calc
    (3:Polynomial K)=2+1:=by norm_num
    _=_:=by rw[two,zero_add]
  have hcoef:p.coeff 3*((2:Polynomial K)+1)=0:=by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using hz
  rwa [CharTwo.two_eq_zero,zero_add,mul_one] at hcoef
 have hdeg:p.natDegree≤4:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree≤4
  rw[natDegree_taylor];exact natDegree_map_le.trans hd4
 have h4:p.coeff 4=0:=(top F x y hd4).trans cut
 have cap:p.natDegree≤2:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases show j=3∨j=4∨4<j by omega with rfl|rfl|hi
  ·exact h3
  ·exact h4
  exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi)
 have hz:p.coeff 0=0:=by
  have a:=biOrdGE_sf0_sf1_of_twOrdGE hw x y fc hord
  dsimp only[p];rw[ordinate_coeff,he]
  exact a.2 0 0 (by decide)
 have h1:p.coeff 1=0:=by
  have b:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 0) dp
  simpa[coeff_derivative] using b
 have h2:p.coeff 2=markCoeff F x 1:=by
  let g:=evalXAt (F.coeff 1) x
  have gd:g.natDegree≤2:=by change (taylor y g).natDegree≤2 at cap;rwa[natDegree_taylor] at cap
  have c:g.coeff 2=markCoeff F x 1:=by simp[g,evalXAt,markCoeff]
  rw[←c]
  change (taylor y g).coeff 2=g.coeff 2
  by_cases gg:g.natDegree=2
  ·rw[←gg,coeff_taylor_natDegree,coeff_natDegree]
  have hlt:(taylor y g).natDegree<2:=by rw[natDegree_taylor];omega
  rw[coeff_eq_zero_of_natDegree_lt hlt,coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree<2)]
 apply Polynomial.ext
 intro j
 rw[coeff_monomial,Finsupp.single_apply]
 rcases show j=0∨j=1∨j=2∨2<j by omega with rfl|rfl|rfl|lt
 ·simpa using hz
 ·simpa using h1
 ·simpa using h2
 rw[if_neg (by omega:¬2=j)]
 exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt lt)

theorem either {w WF k:ℕ} (hw:0<w) (x:K) (y:K[X]) (fc:KerDIdx w WF 1→K[X])
  (F:ContactPoly (Polynomial K)) (he:F=∑ e,cC (fc e)*kerDBasisPoly e.1)
  (hord:twOrdGE (localized x y fc) k) (slope:F.natDegree=1) (dF:contactDeriv F=0)
  (hd4:(F.coeff 1).natDegree≤4) (tr:k=2∨k=1∧quartic F x=0):
  ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k):=by
 rcases tr with rfl|⟨rfl,z⟩
 ·change _=monomial 4 (quartic F x)
  rw[←top F x y hd4]
  exact B6402OrderTwoFibres.form hw x y fc F he hord slope dF hd4
 exact one hw x y fc F he hord slope dF hd4 z

theorem mark_degree {q H:ℕ} (F:ContactPoly (Polynomial K)) (x:K) (k:ℕ) (hf:mixed q F≤ H):
  (markCoeff F x k).natDegree≤ H:=by
 unfold markCoeff
 apply P64Resultant.natDegree_eval_C_le_of_coeff ((F.coeff 1).coeff (2*k)) x H
 intro a;by_cases hz:((F.coeff 1).coeff (2*k)).coeff a=0
 ·simp[hz]
 ·have hi:=(mixed_le_iff _ _ _).mp hf 1 (2*k) a hz;omega
theorem miss (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (z:K) (P:K[X]) (s b k:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s) (onF:evalContact (evalZContact F z) P=0)
  (quart:ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k))
  (retained:(markCoeff F x k).eval z≠0) (miss:P.eval x≠y.eval z)
  (hd:C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s):
  (Polynomial.X-C x)^(2*b)∣evalContact (evalZContact G z) P:=by
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 apply missed_roots_of_resultant (evalZContact F z) (evalZContact G z) P x s b
  (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (unit_at_miss_of_monomial F x y z P _ _ quart retained miss)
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
  (form:ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k)):
  markCoeff F x k≠0:=by
 intro hz
 rw[hz,monomial_zero_right] at form
 change taylor y (evalXAt (F.coeff 1) x)=0 at form
 exact reg ((taylor_eq_zero _ _).mp form)
theorem excluded (F:ContactPoly (Polynomial K)) (q H:ℕ) (height:mixed q F≤ H)
  (x:I→K) (k:I→ℕ) (good:Finset I) (nonzero: ∀ i∈good,markCoeff F (x i) (k i)≠0):
  ∃ E:Finset K,E.card≤ good.card*H∧∀ z∉E,∀ i∈good,(markCoeff F (x i) (k i)).eval z≠0:=by
 classical
 let E:=good.biUnion fun i=> (markCoeff F (x i) (k i)).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card ≤ ∑ i∈good,(markCoeff F (x i) (k i)).roots.toFinset.card:=Finset.card_biUnion_le
   _ ≤ ∑ _i∈good,H:=by
       apply Finset.sum_le_sum;intro i _
       exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (mark_degree F (x i) (k i) height))
   _=_:=by simp
 ·intro z hz i hi he
  apply hz;apply Finset.mem_biUnion.mpr
  exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (nonzero _ hi)).mpr he)⟩
end ProximityPrize.SubmissionBinaryLower.HybridMiss71

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [Fintype R]
theorem capture71 {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg:∀ r,k (reg r)=2∨k (reg r)=1∧B6402RegularWitness.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ excluded:Finset K,excluded.card≤ Fintype.card R*H ∧
   (∀ j a,(((resultant F (source q T u) 1 s).coeff j).coeff a).natDegree≤ T+s*H) ∧
   (∀ i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ∧
   ∀ z∉excluded,∀ P:K[X],P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) →
    triEval (resultant F (source q T u) 1 s) z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have mk (r:R):=HybridMiss71.either hw0 (x (reg r)) (y (reg r)) fc F heq
   (ord (reg r)) slope inv quartic.le (kreg r)
 obtain ⟨excluded,count,safe⟩:=HybridMiss71.excluded F q H height
  (fun r:R=>x (reg r)) (fun r:R=>k (reg r)) Finset.univ
  (fun r _=>HybridMiss71.nonzero F _ _ _ (regF r) (mk r))
 have loc (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply B6402RegularLocator.locator_of_tests F G (x (reg r)) (y (reg r)) (br r) s J (resultantOrder (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ qcap (ordR (reg r)) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=B6402RegularSystem.resultant_weight F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 refine ⟨excluded,by simpa only [Finset.card_univ] using count,zcap,ordR,?_⟩
 intro z hz P pd onF load
 let n (i:I):=if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
 have pow (i:I):(X-C (x i))^(n i)∣evalContact (evalZContact G z) P:=by
  by_cases h:P.eval (x i)=(y i).eval z
  ·simp only[n,ite_eq_left h]
   exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width q T) u)
    (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) h
  simp only[n,ite_eq_right h]
  by_cases d:b i=0
  ·simp[d]
  rcases mark i d with ⟨r,hr,dR⟩|⟨r,hr,dE⟩
  ·have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact HybridMiss71.miss F G (x (reg r)) (y (reg r)) z P s (br r) (k (reg r))
    slope.le Gs onF (mk r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ h) (loc r)
  ·have dep:be r=b (ex r):=dE.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact B6402MissWitness.exceptional_miss (x (ex r)) (y (ex r)) z P fc (decode (width q T) u)
    (er r) (be r) (L r) (exForm r) (exTests r) (heq ▸ onF) (hr.symm ▸ h)
 have dG:=natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
  (B6402WitnessRootLoad.specialize_degree w W G Gw z)
 have vanish:=B6407MixedRegular.zero_of_root_orders x _ n pow (dG.trans_lt load)
 exact triEval_resultant_eq_zero F G 1 s slope.le Gs (by omega) z P onF vanish
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
section
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem cleared71 {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg:∀ r,k (reg r)=2∨k (reg r)=1∧B6402RegularWitness.quartic F (x (reg r))=0)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,resultantOrder (m (reg r)) (k (reg r)) s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[←hr,←hb]
  apply B6402RegularLocator.locator_of_tests F G (x (reg r)) (y (reg r)) (br r) s J (resultantOrder (m (reg r)) (k (reg r)) s)
   slope.le Gs inv Gi _ qcap (ordR (reg r)) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=capture71 hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v proper qcap primary regTests L exForm exTests
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree≤ J+4*s:=by
  change Q.natDegree≤ J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)):=by
  have h:weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
  rw[eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=residual_line x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i):=
   (ordGE_iff proper _ _ _).mp (ordR i)
  omega
 ·intro z hz P fits pd onF agree load
  have load':W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF load'
  rw[eq,P64Cofactor.triEval_mul] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ShiftBound71
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open P64Found P64LineOrder B6402RegularSystem B6407MixedGradedShear
open scoped BigOperators
set_option maxHeartbeats 700000
variable {K:Type} [Field K] [CharP K 2]
def Sites (k m s b J q cap:ℕ) : Type :=
 match k with
 | 1 => OneTests m s b J cap
 | _ => TightTests m s b J q cap
instance (k m s b J q cap:ℕ) : Fintype (Sites k m s b J q cap) := by
 match k with
 | 1 => exact inferInstanceAs (Fintype (OneTests m s b J cap))
 | 0 | _+2 => exact inferInstanceAs (Fintype (TightTests m s b J q cap))
theorem sites_one (m s b J q cap:ℕ):
 Fintype.card (Sites 1 m s b J q cap) = Fintype.card (OneTests m s b J cap):=by
 rfl
theorem sites_two (m s b J q cap:ℕ):
 Fintype.card (Sites 2 m s b J q cap) = Fintype.card (TightTests m s b J q cap):=by
 rfl
variable {w W s q T:ℕ}
noncomputable def mixed_eq (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (k m b J cap : ℕ) : Global K w W s q T →ₗ[K] (Sites k m s b J q cap → K) := by
 match k with
 | 1 => exact one_tests F x y m b J cap
 | 0 | _+2 => exact tight_equations F x y m b J cap
theorem zero_mixed (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k m b J H:ℕ)
  (hw:0<w) (hy:y.natDegree≤q) (hf:mixed q F≤H) (u:Global K w W s q T)
  (hu:mixed_eq F x y k m b J (T+s*H) u=0)
  (ha:(F.coeff 0).natDegree≤5) (hb:(F.coeff 1).natDegree≤4)
  (inv:contactDeriv F=0)
  (kt:k=2∨k=1∧((F.coeff 0).coeff 5).eval (C x)=0∧B6402RegularWitness.quartic F x=0)
  (hg:∀ j≤s,(source q T u).coeff j≠0 → ((source q T u).coeff j).natDegree+j≤J)
  (i j:ℕ) (hi:i<b) (low:resultantOrder m k s≤2*i+j) (high:j≤J+4*s):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 rcases kt with rfl|⟨rfl,z5,z4⟩
 · exact tight_tests_zero F x y m b J H hw hy hf u hu i j hi (by simpa [resultantOrder,mul_comm s 3] using low) high
 · exact tested F x y m b J H hw hy hf u hu ha hb inv z5 z4 hg i j hi (by simpa [resultantOrder] using low)
end ProximityPrize.SubmissionBinaryLower.ShiftBound71
