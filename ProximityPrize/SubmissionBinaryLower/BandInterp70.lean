import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option Elab.async false
set_option linter.all false
section _Merged_HybridTests71
namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 175000
variable {K:Type} [Field K] [CharP K 2]



/-- Every additional ordinate degree costs two spatial orders. -/
def Bound (p:(BiPoly (Polynomial K)))(d:ℕ):Prop:=∀ j:ℕ,(X:(Polynomial K)[X])^(2*(j-d)) ∣ p.coeff j

variable {p q:Polynomial (Polynomial (Polynomial K))} {d e:ℕ}
lemma Bound.mono (h:Bound p d)(a:d≤e):Bound p e:=by
 intro i;exact dvd_trans (pow_dvd_pow _ (by omega:2*(i-e)≤2*(i-d))) (h i)
lemma simple (h:p.natDegree≤d):Bound p d:=by
 intro i
 by_cases le:i≤d
 ·simp[Nat.sub_eq_zero_of_le le]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree < i)]
 exact dvd_zero _
lemma Bound.product (u:Bound p d)(v:Bound q e):Bound (p*q) (d+e):=by
 intro j;rw[coeff_mul];apply Finset.dvd_sum;intro z hz;have zz:=Finset.mem_antidiagonal.mp hz;have a:=mul_dvd_mul (u z.1) (v z.2);rw[←pow_add] at a;exact dvd_trans (pow_dvd_pow _ (by omega)) a
lemma Bound.power (h:Bound p d)(i:ℕ):Bound (p^i) (d*i):=by
 induction i with
 | zero=>rw[pow_zero];apply simple;simp
 | succ i ih=>rw[pow_succ,Nat.mul_succ];exact ih.product h
lemma Bound.sum {ι:Type} {S:Finset ι} {p:ι→(BiPoly (Polynomial K))}(h:∀ i∈S,Bound (p i) d):
    Bound (∑i∈S,p i) d:=by
 intro j;rw[udi];exact Finset.dvd_sum fun i hi=>h i hi j

lemma cap (x:K)(y:(Polynomial K))(h:p.natDegree≤d):Bound (uiq x y p) d:=by
 apply simple;unfold uiq;simp only[RingHom.coe_comp,Function.comp_apply,coe_mapRingHom,coe_compRingHom];exact natDegree_map_le.trans (natDegree_comp_le.trans (by simpa using h))

lemma drop (x:K)(y:(Polynomial K))(h:p.natDegree≤d+1)(top:(X:(Polynomial K)[X])^2 ∣ (p.coeff (d+1)).comp (X+C (C x))):
 Bound (uiq x y p) d:=by
 classical
 rw[p.as_sum_range' (d+2) (by omega),map_sum]
 apply Bound.sum
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,uA28,uAUi]
 rw[Finset.mem_range] at hi
 let Q:(BiPoly (Polynomial K)):=(X+C (C y))^i
 have a:Q.natDegree ≤ i:=natDegree_pow_le.trans (by simp)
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

lemma high (x:K)(y:(Polynomial K))(F G:ContactPoly (Polynomial K))(s J:ℕ)(a:Bound (uiq x y (F.coeff 0)) 4)(b:Bound (uiq x y (F.coeff 1)) 3)(c:∀ j≤s,G.coeff j≠0 → (G.coeff j).natDegree+j≤J) :
 Bound (uiq x y (resultant F G 1 s)) (J+3*s):=by
 rw[unr,map_sum]
 apply Bound.sum
 intro i hi
 rw[map_mul,map_mul,map_pow,map_pow]
 rw[Finset.mem_range] at hi
 by_cases z:G.coeff i=0
 ·rw[z,map_zero,zero_mul,zero_mul];apply simple;simp
 have v:=c i (by omega) z
 exact (((cap x y (le_refl (G.coeff i).natDegree)).product (a.power i)).product
  (b.power (s-i))).mono (by omega)

lemma upper_zero {p:(BiPoly (Polynomial K))} {J s i j:ℕ}(h:Bound p (J+3*s))(a:J+3*s+i<j):
    (p.coeff j).coeff (2*i)=0:=by
 have v:=h j;rw[X_pow_dvd_iff] at v;exact v (2*i) (by omega)
end ProximityPrize.SubmissionBinaryLower.uom

namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ucq
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 250000
variable {K:Type} [Field K] [CharP K 2]

lemma double_at {R:Type} [CommRing R](v:R[X])(z:R)(h:v.eval z=0)(d:v.derivative.eval z=0):
 X^2 ∣ v.comp (X+C z):=by
 let p:=v.comp (X+C z);have q:p.eval 0=0:=by simp[p,eval_comp,h]
 have t:p.derivative.eval 0=0:=by simp[p,derivative_comp,eval_comp,d]
 obtain ⟨a,ha⟩:X∣p:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact q
 change _ ∣ p;rw[ha,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at t;rw[ha,sq];exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact t)

lemma uCSF (F:ContactPoly (Polynomial K))(x:K)(y:Polynomial K)(c:(F.coeff 0).natDegree≤5)(d:(F.coeff 1).natDegree≤4)(a:contactDeriv F=0)(b:((F.coeff 0).coeff 5).eval (C x)=0)(h:((F.coeff 1).coeff 4).eval (C x)=0):
 Bound (uiq x y (F.coeff 0)) 4 ∧ Bound (uiq x y (F.coeff 1)) 3:=by
 have va:dXBi (F.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 0) a
 have f:dXBi (F.coeff 1)+(F.coeff 0).derivative=0:=by
  simpa [uhv] using congrArg (fun p:ContactPoly (Polynomial K)=>p.coeff 1) a
 constructor
 ·apply drop x y c
  apply double_at _ _ b
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 5) va
  simp only[coeff_dXBi,coeff_zero] at e
  rw[e,eval_zero]
 ·apply drop x y d
  apply double_at _ _ h
  have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 4) f
  simp only[coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at e
  have g:=congrArg (fun p:(Polynomial K)[X]=>p.eval (C x)) e
  simp only[eval_add,eval_mul,eval_zero,show 4+1=5 by rfl,b,zero_mul,mul_zero,add_zero] at g
  exact g
end ProximityPrize.SubmissionBinaryLower.uom

namespace ProximityPrize.SubmissionBinaryLower.uom
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW ucV ubo
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 450000
variable {K:Type} [Field K] [CharP K 2]
def uyh (m s i:ℕ):=2*m+s-2*i
abbrev OneSlice (m s b J:ℕ):=Σ i:Fin b,Fin (J+3*s+i-uyh m s i+1)
abbrev OneTests (m s b J cap:ℕ):=OneSlice m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def one_tests (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J cap:ℕ) : Global K w W s q T →ₗ[K] (OneTests m s b J cap → K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (uyh m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma one_zero (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)(n:0< w)(o:y.natDegree≤ q)(e:mixed q F≤ H)(u:Global K w W s q T)(k:one_tests F x y m b J (T+s*H) u=0)(i j:ℕ)(f:i< b)(r:2*m+s≤2*i+j)(p:j≤ J+3*s+i) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have c:uyh m s i≤ j:=by unfold uyh;omega
 have g:j-uyh m s i<J+3*s+i-uyh m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 ·have a:=congrFun k (⟨⟨⟨i,f⟩,⟨j-uyh m s i,g⟩⟩,⟨l,hl⟩⟩:OneTests m s b J (T+s*H))
  change (((phi F x y u).coeff (uyh m s i+(j-uyh m s i))).coeff (2*i)).coeff l=0 at a
  simpa only [Nat.add_sub_of_le c,coeff_zero] using a
 ·rw[coeff_zero]
  by_contra hn
  have h:=uv9 F (source q T u) q H T s e (unI n u).2.2.2
  have d:=ut7.uw4 _ x y q (T+s*H) h o (2*i) j l hn
  simp only[zero_mul,zero_add,one_mul] at d
  omega

lemma count (m s b J cap:ℕ)(c:2*m≤J+2*s)(a:b≤m):
 Fintype.card (OneTests m s b J cap)=(b*(J+2*s-2*m+1)+3*(b*(b-1)/2))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma];congr 1;simp only[Fintype.card_fin];rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+3*s+i-uyh m s i+1)]
 rw [Finset.sum_congr rfl (g:=fun i=>J+2*s-2*m+1+3*i) (by
  intro i hi;rw[Finset.mem_range] at hi;unfold uyh;omega)]
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,←Finset.mul_sum,Finset.sum_range_id]

lemma tested (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)(n:0<w)(o:y.natDegree≤q)(g:mixed q F≤H)(u:Global K w W s q T)(l:one_tests F x y m b J (T+s*H) u=0)(e:(F.coeff 0).natDegree≤5)(f:(F.coeff 1).natDegree≤4)(c:contactDeriv F=0)(r:((F.coeff 0).coeff 5).eval (C x)=0)(p:((F.coeff 1).coeff 4).eval (C x)=0)(h:∀ j≤s,(source q T u).coeff j≠0 → ((source q T u).coeff j).natDegree+j≤J)(i j:ℕ)(k:i<b)(d:2*m+s≤2*i+j):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 by_cases a:j≤J+3*s+i
 ·exact one_zero F x y m b J H n o g u l i j k d a
 obtain ⟨h1,h2⟩:=uCSF F x y e f c r p
 exact upper_zero (high x y F (source q T u) s J h1 h2 h) (by omega)
end ProximityPrize.SubmissionBinaryLower.uom

namespace ProximityPrize.SubmissionBinaryLower.uADK
open Polynomial ubi ubw ucq
open ujb ucz ucK umH
open udC ueF ucV
open ul7 und
open scoped BigOperators
set_option maxHeartbeats 480000
variable {K:Type} [Field K] [CharP K 2]
noncomputable def markCoeff (F:ContactPoly (Polynomial K))(x:K)(k:ℕ):=
 ((F.coeff 1).coeff (2*k)).eval (C x)
lemma one {w WF:ℕ}(hw:0< w)(x:K)(y:K[X])(d:KerDIdx w WF 1→K[X])(F:ContactPoly (Polynomial K))(he:F=∑ e,cC (d e)*ucS e.1)(n:twOrdGE (localized x y d) 1)(aa:F.natDegree=1)(t:contactDeriv F=0)(i:(F.coeff 1).natDegree≤4)(cut:quartic F x=0):
  let p:=ordinateHom x y (F.coeff 1)
  p=monomial 2 (markCoeff F x 1):=by
 intro p
 have q:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have v:dXBi (0:BiPoly (Polynomial K))=0:=by apply Polynomial.ext;intro j;simp[coeff_dXBi]
 have o:(F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K)=> g.coeff 2) t
  simpa [uhv,q,v] using h
 have k:p.derivative=0:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
  rw[←taylor_derivative,derivative_map,o,Polynomial.map_zero,map_zero]
 have h3:p.coeff 3=0:=by
  have f:=congrArg (fun h:Polynomial (Polynomial K)=> h.coeff 2) k
  have ab:(3:Polynomial K)=1:=by
   have s:(2:Polynomial K)=0:=CharTwo.two_eq_zero
   calc
    (3:Polynomial K)=2+1:=by norm_num
    _=_:=by rw[s,zero_add]
  have l:p.coeff 3*((2:Polynomial K)+1)=0:=by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using f
  rwa [CharTwo.two_eq_zero,zero_add,mul_one] at l
 have m:p.natDegree≤4:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree≤4
  rw[natDegree_taylor];exact natDegree_map_le.trans i
 have h4:p.coeff 4=0:=(top F x y i).trans cut
 have cap:p.natDegree≤2:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases show j=3∨j=4∨4<j by omega with rfl|rfl|hi
  ·exact h3
  ·exact h4
  exact coeff_eq_zero_of_natDegree_lt (m.trans_lt hi)
 have f:p.coeff 0=0:=by
  have a:=uADv hw x y d n
  dsimp only[p];rw[uABU,he]
  exact a.2 0 0 (by decide)
 have h1:p.coeff 1=0:=by
  have b:=congrArg (fun h:Polynomial (Polynomial K)=>h.coeff 0) k
  simpa[coeff_derivative] using b
 have h2:p.coeff 2=markCoeff F x 1:=by
  let g:=evalXAt (F.coeff 1) x
  have gd:g.natDegree≤2:=by change (taylor y g).natDegree≤2 at cap;rwa[natDegree_taylor] at cap
  have c:g.coeff 2=markCoeff F x 1:=by simp[g,evalXAt,markCoeff]
  rw[←c]
  change (taylor y g).coeff 2=g.coeff 2
  by_cases z:g.natDegree=2
  ·rw[←z,coeff_taylor_natDegree,coeff_natDegree]
  have r:(taylor y g).natDegree<2:=by rw[natDegree_taylor];omega
  rw[coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree<2)]
 apply Polynomial.ext
 intro j
 rw[coeff_monomial,Finsupp.single_apply]
 rcases show j=0∨j=1∨j=2∨2<j by omega with rfl|rfl|rfl|lt
 ·simpa using f
 ·simpa using h1
 ·simpa using h2
 rw[if_neg (by omega:¬2=j)]
 exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt lt)

lemma either {w WF k:ℕ}(h:0<w)(x:K)(y:K[X])(a:KerDIdx w WF 1→K[X])(F:ContactPoly (Polynomial K))(g:F=∑ e,cC (a e)*ucS e.1)(d:twOrdGE (localized x y a) k)(c:F.natDegree=1)(f:contactDeriv F=0)(b:(F.coeff 1).natDegree≤4)(i:k=2∨k=1∧quartic F x=0):
  ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k):=by
 rcases i with rfl|⟨rfl,z⟩
 ·change _=monomial 4 (quartic F x)
  rw[←top F x y b]
  exact u9P.form h x y a F g d c f b
 exact one h x y a F g d c f b z

lemma uCWs {q H:ℕ}(F:ContactPoly (Polynomial K))(x:K)(k:ℕ)(c:mixed q F≤ H):
  (markCoeff F x k).natDegree≤ H:=by
 unfold markCoeff
 apply uoN.uAGa ((F.coeff 1).coeff (2*k)) x H
 intro a;by_cases b:((F.coeff 1).coeff (2*k)).coeff a=0
 ·simp[b]
 ·have d:=(ujW _ _ _).mp c 1 (2*k) a b;omega
lemma miss (F G:ContactPoly (Polynomial K))(x:K)(y:K[X])(z:K)(P:K[X])(s b k:ℕ)(e:F.natDegree≤1)(f:G.natDegree≤ s)(d:evalContact (ubu F z) P=0)(c:ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k))(a:(markCoeff F x k).eval z≠0)(miss:P.eval x≠y.eval z)(g:C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s):
  (Polynomial.X-C x)^(2*b)∣evalContact (ubu G z) P:=by
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 apply uA88 (ubu F z) (ubu G z) P x s b
  (natDegree_map_le.trans e) (natDegree_map_le.trans f) d (uBPr F x y z P _ _ c a miss)
 obtain ⟨p,hp⟩:=g;refine ⟨φ p,?_⟩;have he:=congrArg φ hp;rw[map_mul,map_pow] at he;have h:φ (C ((Polynomial.X:(Polynomial K)[X])-C (C x)))=C (Polynomial.X-C x):=by simp[φ]
 rw[h] at he;change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_;exact (Polynomial.resultant_map_map F G 1 s φ).trans he
variable {I:Type*}
lemma nonzero (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k:ℕ)(b:evalXAt (F.coeff 1) x≠0)(a:ordinateHom x y (F.coeff 1)=monomial (2*k) (markCoeff F x k)):
  markCoeff F x k≠0:=by
 intro c;rw[c,monomial_zero_right] at a;change taylor y (evalXAt (F.coeff 1) x)=0 at a;exact b ((taylor_eq_zero _ _).mp a)
lemma excluded (F:ContactPoly (Polynomial K))(q H:ℕ)(height:mixed q F≤ H)(x:I→K)(k:I→ℕ)(a:Finset I)(b: ∀ i∈a,markCoeff F (x i) (k i)≠0):
  ∃ E:Finset K,E.card≤ a.card*H∧∀ z∉E,∀ i∈a,(markCoeff F (x i) (k i)).eval z≠0:=by
 classical
 let E:=a.biUnion fun i=> (markCoeff F (x i) (k i)).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card ≤ ∑ i∈a,(markCoeff F (x i) (k i)).roots.toFinset.card:=Finset.card_biUnion_le
   _ ≤ ∑ _i∈a,H:=by
       apply Finset.sum_le_sum;intro i _
       exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (uCWs F (x i) (k i) height))
   _=_:=by simp
 ·intro z hz i hi he
  apply hz;apply Finset.mem_biUnion.mpr
  exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (b _ hi)).mpr he)⟩
end ProximityPrize.SubmissionBinaryLower.uADK

namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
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
local notation (priority := high) "X" => Polynomial.X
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
def Sites (k m s b J q cap:ℕ) : Type :=
 match k with
 | 1=>OneTests m s b J cap
 | _=>TightTests m s b J q cap
instance (k m s b J q cap:ℕ) : Fintype (Sites k m s b J q cap):=by
 match k with
 | 1=>exact inferInstanceAs (Fintype (OneTests m s b J cap))
 | 0 | _+2=>exact inferInstanceAs (Fintype (TightTests m s b J q cap))
lemma sites_one (m s b J q cap:ℕ):
 Fintype.card (Sites 1 m s b J q cap) = Fintype.card (OneTests m s b J cap):=by
 rfl
lemma sites_two (m s b J q cap:ℕ):
 Fintype.card (Sites 2 m s b J q cap) = Fintype.card (TightTests m s b J q cap):=by
 rfl
variable {w W s q T:ℕ}
noncomputable def mixed_eq (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k m b J cap:ℕ) : Global K w W s q T →ₗ[K] (Sites k m s b J q cap → K):=by
 match k with
 | 1=>exact one_tests F x y m b J cap
 | 0 | _+2=>exact uACT F x y m b J cap
lemma zero_mixed (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k m b J H:ℕ)(f:0<w)(g:y.natDegree≤q)(c:mixed q F≤H)(u:Global K w W s q T)(e:mixed_eq F x y k m b J (T+s*H) u=0)(n:(F.coeff 0).natDegree≤5)(o:(F.coeff 1).natDegree≤4)(l:contactDeriv F=0)(r:k=2∨k=1∧((F.coeff 0).coeff 5).eval (C x)=0∧und.quartic F x=0)(p:∀ j≤s,(source q T u).coeff j≠0 → ((source q T u).coeff j).natDegree+j≤J)(i j:ℕ)(d:i<b)(a:resultantOrder m k s≤2*i+j)(h:j≤J+4*s):
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 rcases r with rfl|⟨rfl,z5,z4⟩
 · exact uAms F x y m b J H f g c u e i j d (by simpa [resultantOrder,mul_comm s 3] using a) h
 · exact tested F x y m b J H f g c u e n o l z5 z4 p i j d (by simpa [resultantOrder] using a)
end ProximityPrize.SubmissionBinaryLower.uom
end _Merged_HybridTests71
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open uAYL
lemma uDzU {s m M k J r q T l:ℕ}(hr:1<=r)(f:LP)(z:twOrdGE f k)(y:∃a b,a+b=k/\twCoeff f a b≠0)(p:r<s -> f.coeff 0≠0 /\ ∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))(v:Pick m (M-k) (s-1) r (J-5) q T->K)(o:twOrdGE (0-f*evalV (includeV v)) M /\
      ∀ _ : r<s,∀i,i<=J -> Bounds ((0-f*evalV (includeV v)).coeff i) (r+2*i) J l) : v=0:=by
  let c:=decode (localWidth q T) (includeV v);have d:=uxQ (u3K (A:=Polynomial K) M) o.1;rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at d
  have hz:twOrdGE (multiplier c) (M-k):=by
    by_cases le:k<=M
    . by_contra hn
      have g:=uAGt z y hn;rw [Nat.add_sub_cancel' le] at g;exact g d
    . rw [show M-k=0 by omega]
      exact unY _
  apply uCOA;refine uBUp (J:=J-5) hr c (uAhN v) hz ?_;intro i hi
  by_cases h:r<s
  . refine uDa9 (p h).1 (p h).2 i ?_
    intro j hj;have b:=o.2 h j (by omega)
    have t:Bounds (0:Fibre K) (r+2*j) J l:=(in_box _ _ _ _).mp (Submodule.zero_mem _);have n:=t.sub b;rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at n;exact n.slope
  . have x:Series (multiplier c) r (J-5) T:=by
      apply uAi9;intro j hn;have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
      have w:=u0F (fun e:LocalBasisIdx m (s-1)=>q*localWeight e.1)
        T (includeV v) j hn
      exact ⟨by omega,(uAhN v j hn).2,(Nat.le_add_right _ _).trans w⟩
    exact (x i).slope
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
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m<=n)(i:LocalBasisIdx m s):LocalBasisIdx n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2;exact (ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩
def restrictV (h:m<=n)(v:Seeds n s q T -> K) : Seeds m s q T -> K :=
  fun a=>v ⟨emb h a.1,a.2⟩
lemma trim (h:m<=n)(v:Seeds n s q T->K) :
    twOrdGE (evalV v - evalV (restrictV h v)) m:=by
  let a:=decode (localWidth q T) v;let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:LocalBasisIdx n s):LP:=locC (a i)*udE i.1
  have b:evalV (restrictV h v)=∑i∈B,f i:=by
    change multiplier (decode (localWidth q T) (restrictV h v))=_;unfold multiplier;apply Finset.sum_bij (fun i _=>emb h i)
    . intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
    . intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s=>x.val) he)
    . intro i hi
      obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
      have mem:i.1∈uvv m s :=
        (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    . intro i _
      rfl
  rw[b];let c (i:LocalBasisIdx n s):K[X]:=if depth i.1<m then 0 else a i
  have d:evalV v - ∑i∈B,f i=multiplier c:=by
    change (∑i,f i)-∑i∈B,f i=_;unfold B multiplier;rw [Finset.sum_filter,<-Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
    by_cases hi:depth i.1<m <;> simp [c,f,hi,locC]
  rw[d];exact uBAF c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))
lemma uDyq {M k:ℕ}(h:M<=n)(v:Seeds (n-k) s q T->K)(G F:LP)(c:twOrdGE F k)(d:twOrdGE (G-F*evalV v) M) :
    twOrdGE (G-F*evalV (restrictV (Nat.sub_le_sub_right h k) v)) M:=by
  have b:=u1J (show M<=k+(M-k) by omega)
    (ulc c (trim (Nat.sub_le_sub_right h k) v))
  have a:=uwI d b;rw [mul_sub,sub_add_sub_cancel] at a;exact a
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
lemma uBPQ {K:Type} [Field K] {w W s J:ℕ}(b:0<w)(c:KerDIdx w W s->K[X])(a:totalDegree (∑e,cC (c e)*ucS e.1)<=J) :
    ∀e,c e≠0 -> uck.grade e.1<=J:=by
  intro e hn
  by_contra h
  unfold uck.grade at h;have he:=upw.mp a e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn;rw[<-coord_sum b c e];simp only[coord,he,coeff_zero]
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
end
end ProximityPrize.SubmissionBinaryLower.udj
