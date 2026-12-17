import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushInf51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDivide51
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
    (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
    (hd:h.natDegree≤4)
    (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
            eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem skyBound (i:I) (hc:WeightedCap w H h)
    (bj:2*G+3*H+w≤ J+2)
    (bn:form B e (P i) (Q i)≠0):
    (form B e (P i) (Q i)).natDegree+2*G+3*(H+4*(Q i).natDegree) ≤
      J+e*(Q i).natDegree+2*(form g 0 (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
  have r:=v.cleared N hd eq i
  have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
  rw [r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg natDegree r
  rw [natDegree_mul bn (pow_ne_zero _ (v.qn i)),
    natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
    natDegree_mul nz'' (right_ne_zero_of_mul nz'),
    natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
    Nat.add_mul,Nat.mul_assoc] at d0
  have f:=form_deg (d:=4) hc (v.pd i)
  have f2:=ratio2_bound _ _ (right_ne_zero_of_mul nz')
  have f3:=v.pd i
  omega

include v N hd eq in
theorem skyRaw (i:I) (hc:WeightedCap w H h)
    (bj:2*G+3*H+w≤ J+2) (hn:form h 4 (P i) (Q i)≠0):
    X^(3*valueG w H 4 h P Q none i+2*valueG w G 0 g P Q none i)∣
    form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
  rw [valueG,valueG,up,dn,form_place e v.bc (v.pd i),
    form_place 0 v.gc (v.pd i),form_place 4 hc (v.pd i)]
  simp only [uni]
  by_cases bn:form B e (P i) (Q i)=0
  · simp [bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
  have n:=uni_ne bn (J+e*(Q i).natDegree) none
  rw [uni] at n
  rw [←sub_zero (X:L[X]), ←C_0 (R:=L)]
  apply (le_rootMultiplicity_iff (a:=0) n).mp
  have a:=form_deg (d:=0) v.gc (v.pd i)
  have b:=form_deg (d:=4) hc (v.pd i)
  rw [reflection_order _ _ (v.fn i) a,reflection_order _ _ hn b,
    reflection_order _ _ bn (form_deg v.bc (v.pd i))]
  have de:=v.skyBound N hd eq i hc bj bn
  rw [zero_mul,add_zero] at a
  omega
#print axioms skyRaw
end Sheet

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
open B6401KerD2
variable {w t:ℕ} {g B:L[X][X]}
structure Tier (w t:ℕ) (g B:L[X][X]) where
   G:ℕ
   J:ℕ
   d:ℕ
   e:ℕ
   gd:g.natDegree≤ d
   bd:B.natDegree≤ e
   top:g.natDegree=d∨B.natDegree=e∧B≠0
   low:2*d+14≤ e
   high:e≤2*d+15
   dm:d≤55
   bg:(e=2*d+15→ d*w+591000≤ G)
   ge:2*G+3*(4*w+t)+w≤ J+2
   le:J+1≤2*G+3*(4*w+t)+w
   lead:d*w≤ G
   gc:WeightedCap w G g
   bc:WeightedCap w J B
   reach:(∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=G)∨(∃j:ℕ,B.coeff j≠0∧(B.coeff j).natDegree+j*w=J)

omit [CharP L 2] in
theorem reach_top (g:L[X][X]) (gn:g≠0) (w:ℕ):
    ∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=wdegBi w g:=by
   obtain ⟨j,hj,s⟩:=g.support.exists_mem_eq_sup (support_nonempty.mpr gn)
        (fun j=>(g.coeff j).natDegree+j*w)
   exact ⟨j,mem_support_iff.mp hj,s.symm⟩

omit [CharP L 2] in
theorem full_cap (g:L[X][X]) (w:ℕ):WeightedCap w (wdegBi w g) g:=by
   intro i hi
   exact Finset.le_sup (f:=fun i=>(g.coeff i).natDegree+i*w) (mem_support_iff.mpr hi)

omit [CharP L 2] in
theorem weight_min (g:L[X][X]) (w:ℕ):g.natDegree*w≤ wdegBi w g:=by
   by_cases n:g=0
   · rw [n,natDegree_zero,zero_mul];omega
   exact (Nat.le_add_left _ _).trans (full_cap g w g.natDegree (leadingCoeff_ne_zero.mpr n))

omit [CharP L 2] in
theorem tier_of (gn:g≠0) (gd:g.natDegree≤55) (bd:B.natDegree≤124)
    (wl:1048575≤ w) (tu:t≤305000):Nonempty (Tier w t g B):=by
   let d:=max g.natDegree ((B.natDegree-14)/2)
   let e:=max B.natDegree (2*d+14)
   let z:=3*(4*w+t)+w
   let G:=max (wdegBi w g) ((wdegBi w B+2-z)/2)
   let J:=max (wdegBi w B) (2*G+z-2)
   have gd':g.natDegree≤ d:=le_max_left _ _
   have bd':B.natDegree≤ e:=le_max_left _ _
   have lo:2*d+14≤ e:=le_max_right _ _
   have dg:wdegBi w g≤ G:=le_max_left _ _
   have db:wdegBi w B≤ J:=le_max_left _ _
   have le:J+1≤2*G+3*(4*w+t)+w:=by unfold J G z;omega
   have ge:2*G+3*(4*w+t)+w≤ J+2:=by unfold J z;omega
   have top:g.natDegree=d∨B.natDegree=e∧B≠0:=by
      by_cases n:B=0
      · left;unfold d;rw [n,natDegree_zero];omega
      by_cases r:g.natDegree=d
      · exact Or.inl r
      right;refine ⟨?_,n⟩
      unfold e d;unfold d at r
      omega
   have bg (ep:B.natDegree=e) (k:ℕ) (kb:2*d+14+k≤ e):
        (2*d+14+k)*w≤ J:=(Nat.mul_le_mul_right w (kb.trans_eq ep.symm)).trans ((weight_min B w).trans db)
   refine ⟨⟨G,J,d,e,gd',bd',top,lo,by unfold e d;omega,by unfold d;omega,?_,ge,le,?_,
       fun j n=>(full_cap g w j n).trans dg,fun j n=>(full_cap B w j n).trans db,?_⟩⟩
   · intro eq
     have ep:B.natDegree=e:=by unfold e at *;omega
     have h:=bg ep 1 (by omega)
     rw [show (2*d+14+1)*w=2*(d*w)+15*w by ring] at h
     omega
   · rcases top with a|⟨ep,_⟩
     · rw [←a];exact (weight_min g w).trans dg
     have h:=bg ep 0 (by omega)
     rw [show (2*d+14+0)*w=2*(d*w)+14*w by ring] at h
     omega
   by_cases n:G=wdegBi w g
   · left;rw [n];exact reach_top g gn w
   right
   have je:J=wdegBi w B:=by unfold J G;unfold G at n;omega
   have bn:B≠0:=by
     intro z'
     rw [z'] at je
     simp [wdegBi] at je
     omega
   rw [je]
   exact reach_top B bn w
#print axioms tier_of

end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y

variable {p q r s:L[X]} {A:L[X][X]} {d:ℕ}
omit [CharP L 2] in
theorem form_nz (qd:q≠0) (ad:A.natDegree≤ d)
    (an:V(ψ p/ψ q) A≠0):form A d p q≠0:=by
   have n:ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qd
   intro z
   apply mul_ne_zero (pow_ne_zero d n) an
   have a:=congrArg ψ z
   rw [form_map,form_eval _ _ _ _ n (natDegree_map_le.trans ad),eval_map,_root_.map_zero] at a
   exact a

omit [CharP L 2] in
theorem pair_nz (qn:q≠0) (sn:s≠0) (ne:ψ p/ψ q≠ψ r/ψ s):p*s-q*r≠0:=by
   have n (q:L[X]) (qn:q≠0):ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qn
   intro z
   apply ne
   apply (div_eq_div_iff (n q qn) (n s sn)).mpr
   rw [←map_mul,←map_mul,sub_eq_zero.mp z,mul_comm q]

omit [CharP L 2] in
theorem pair_good (cp:IsCoprime p q) (x:L):p.eval x≠0∨q.eval x≠0:=by
   by_contra! h
   obtain ⟨a,b,e⟩:=cp
   have eq:=congrArg (eval x) e
   simp only [eval_add,eval_mul,h.1,h.2,mul_zero,zero_add,eval_one] at eq
   exact zero_ne_one eq
#print axioms form_nz

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}

def tord (T:L[X]) (x:Option L):ℕ:=Option.elim x 0 (fun x=>rootMultiplicity x T)

def SplitT (h g:L[X][X]) (T Q:L[X]):Prop:=
    ∃R:L[X],Q∣R*T∧R≠0∧IsCoprime R T∧IsCoprime R (h.coeff 4*g.coeff 0)

omit [CharP L 2] in
theorem at_pole (p:L[X][X]) (d:ℕ) (u v:L[X]) (x:L) (e:v.eval x=0):
    (form p d u v).eval x=(p.coeff d).eval x*(u.eval x)^d:=by
   rw [←coe_evalRingHom,form_map,form]
   rw [Finset.sum_eq_single d]
   · rw [coeff_map,Nat.sub_self,pow_zero,mul_one]
   · intro i hi ne
     have a:(d-i)≠0:=by have:=Finset.mem_range.mp hi;omega
     rw [coe_evalRingHom,e,zero_pow a,mul_zero]
   · intro no
     exact (no (Finset.mem_range.mpr (by omega))).elim
omit [CharP L 2] in
theorem split_ord {h g:L[X][X]} {T P Q:L[X]} (x:L) (sp:SplitT h g T Q)
    (pq:P.eval x≠0∨Q.eval x≠0) (tn:T≠0):
    rootMultiplicity x Q≤ rootMultiplicity x T ∨
       rootMultiplicity x (form h 4 P Q)=0∧rootMultiplicity x (form g 0 P Q)=0:=by
   obtain ⟨R,d,rn,rt,cp⟩:=sp
   by_cases r:R.eval x=0
   · by_cases q:Q.eval x=0
     · right
       have b:=(pair_good cp x).resolve_left (not_not.mpr r)
       rw [eval_mul] at b
       have p:=pq.resolve_right (not_not.mpr q)
       refine ⟨rootMultiplicity_eq_zero ?_,rootMultiplicity_eq_zero ?_⟩
       · change (form h 4 P Q).eval x≠0
         rw [at_pole _ _ _ _ _ q]
         exact mul_ne_zero (left_ne_zero_of_mul b) (pow_ne_zero _ p)
       · change (form g 0 P Q).eval x≠0
         rw [at_pole _ _ _ _ _ q]
         exact mul_ne_zero (right_ne_zero_of_mul b) (pow_ne_zero _ p)
     left;rw [rootMultiplicity_eq_zero q];exact Nat.zero_le _
   left
   have n:=mul_ne_zero rn tn
   have l:rootMultiplicity x Q≤ rootMultiplicity x (R*T):=
      (le_rootMultiplicity_iff n).mpr ((pow_rootMultiplicity_dvd Q x).trans d)
   rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero r,zero_add] at l
#print axioms split_ord

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
    (hd:h.natDegree≤4)
    (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
            eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
omit [CharP L 2] in
theorem multiplicity_pow (x:L) {p:L[X]} (pn:p≠0) (m:ℕ):
    rootMultiplicity x (p^m)=m*rootMultiplicity x p:=by
   induction m with
   | zero=>simp
   | succ m ih=>
     rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

include v N hd eq in
theorem ground_bound (i:I) (x:L) (T:L[X]) (tn:T≠0) (sp:SplitT h g T (Q i))
    (top:13≤ e)
    (bn:form B e (P i) (Q i)≠0):
    3*rootMultiplicity x (form h 4 (P i) (Q i))+2*rootMultiplicity x (form g 0 (P i) (Q i))≤
      rootMultiplicity x (form B e (P i) (Q i))+2*rootMultiplicity x T:=by
   rcases split_ord x sp (v.pq i x) tn with m|⟨a,b⟩
   case inr=>rw [a,b];omega
   have r:=v.cleared N hd eq i
   have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
   rw [r] at nz
   have nz':=left_ne_zero_of_mul nz
   have nz'':=left_ne_zero_of_mul nz'
   have d0:=congrArg (rootMultiplicity x) r
   have hn:=fun a:L[X]=>show a^3≠0→ a≠0 from fun e z=>e (by rw [z];simp)
   rw [rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn i))),
     rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
     multiplicity_pow x (v.qn i),multiplicity_pow x (v.qn i),multiplicity_pow x (v.fn i),
     multiplicity_pow x (hn _ (right_ne_zero_of_mul nz''))] at d0
   have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q i)) top
   omega
#print axioms ground_bound
end
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
    (hd:h.natDegree≤4)
    (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
            eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem rawVertical (T:L[X]) (tn:T≠0) (sp:∀i,SplitT h g T (Q i))
    (top:13≤ e) (hc:WeightedCap w H h)
    (bj:2*G+3*H+w≤ J+2) (hn:∀i,form h 4 (P i) (Q i)≠0) (x:Option L) (i:I):
    X^(3*valueG w H 4 h P Q x i+2*valueG w G 0 g P Q x i) ∣
    X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i):=by
   cases x with
   | none=>
      change _∣X^(2*0)*_
      rw [mul_zero,pow_zero,one_mul]
      exact v.skyRaw N hd eq i hc bj (hn i)
   | some x=>
      rw [valueG,valueG,up,dn,form_place e v.bc (v.pd i),
        form_place 0 v.gc (v.pd i),form_place 4 hc (v.pd i),
        orderSome (hn i),orderSome (v.fn i)]
      by_cases bn:form B e (P i) (Q i)=0
      · simp [uni,bn]
      have n:=uni_ne bn (J+e*(Q i).natDegree) (some x)
      rw [mul_comm (X^_),←sub_zero (X:L[X]),←C_0 (R:=L)]
      apply (le_rootMultiplicity_iff (a:=0) (mul_ne_zero n
         (pow_ne_zero _ (by simp:(X:L[X])-C 0≠0)))).mp
      rw [rootMultiplicity_mul_X_sub_C_pow n,orderSome bn]
      exact v.ground_bound N hd eq i x T tn (sp i) top bn
#print axioms rawVertical
end
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
variable [Fintype I]

def massV (G d:ℕ) (Q:I→ L[X]):ℝ:=
   (Fintype.card I:ℝ)*G+d*(∑i,((Q i).natDegree:ℝ))
def massK (V:Finset L) (k:Option L→ I→ℕ):ℝ:= ∑x∈places V,∑i,(k x i:ℝ)
def areaD (w:ℕ) (Q:I→ L[X]):ℝ:=
   ((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*w+2*(∑i,((Q i).natDegree:ℝ)))

theorem diagSum (D:I→ I→ℝ) (M b:I→ℝ) (W:ℝ)
    (diag:∀i,D i i=M i) (cross:∀i j,i≠j→ D i j≤ W+b i+b j):
    ∑i,∑j,D i j≤(∑i,M i)+((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*W+2*∑i,b i):=by
   have e (i j:I):D i j≤ (W+b i+b j)+(if i=j then M i-W-b i-b i else 0):=by
      split
      · next h=>subst j;rw [diag];linarith
      · next n=>rw [add_zero];exact cross i j n
   apply le_trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>e i j)
   have inner (i:I):
     ∑j,((W+b i+b j)+(if i=j then M i-W-b i-b i else 0)) =
       (Fintype.card I:ℝ)*(W+b i)+(∑j,b j)+(M i-W-b i-b i):=by
     rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
         nsmul_eq_mul,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
   simp_rw [inner]
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
   exact le_of_eq (by ring)

namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem totalV (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V):
   (∑x∈places V,∑i,(valueG w G d g P Q x i:ℝ))=massV G d Q:=by
   rw [Finset.sum_comm]
   have a (i:I):(∑x∈places V,(valueG w G d g P Q x i:ℝ))=(G:ℝ)+d*(Q i).natDegree:=by
     exact_mod_cast h.sum_value V i (inc i)
   simp_rw [a]
   rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   rfl
#print axioms totalV
end Sheet

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}

namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
variable (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V) (k:Option L→ I→ℕ)
section
include h inc
theorem diagPrice:
  (∑x∈places V,∑i,∑j,depth w G d g P Q k x i j)≤
    2*massV G d Q+massK V k+areaD w Q:=by
   let D (i j:I):= ∑x∈places V,depth w G d g P Q k x i j
   let M (i:I):= ∑x∈places V,(capM w G d g P Q k x i:ℝ)
   have diag (i:I):D i i=M i:=by
     apply Finset.sum_congr rfl
     intro x _
     unfold depth kernel
     rw [mul_comm (dn Q x i),sub_self,if_pos rfl,min_self]
   have off (i j:I) (n:i≠j):D i j≤(w:ℝ)+(Q i).natDegree+(Q j).natDegree:=by
     apply le_trans (b:=∑x∈places V,((up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0:ℝ))
     · apply Finset.sum_le_sum
       intro x _
       unfold depth kernel
       rw [if_neg (h.pair_ne x n)]
       exact_mod_cast min_le_right _ _
     exact_mod_cast h.sum_pair V n
   have m:(∑i,M i)=2*massV G d Q+massK V k:=by
      unfold M capM
      rw [Finset.sum_comm]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,←Finset.mul_sum,
        h.totalV V inc,massK]
   have d:=diagSum D M (fun i=>(Q i).natDegree) (w:ℝ) diag off
   rw [m] at d
   apply le_trans _ d
   rw [Finset.sum_comm]
   exact le_of_eq (Finset.sum_congr rfl fun _ _=> Finset.sum_comm)
#print axioms diagPrice

omit inc in
theorem resPrice:
   (∑x∈places V,((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ))
      ≤ (e:ℝ)*G+d*J-d*e*w:=by
   have y:d*e*w≤ e*G+d*J:=by
      have u:=Nat.mul_le_mul_right e h.lower
      rw [show d*w*e=d*e*w by ring,mul_comm G e] at u
      omega
   have a:=Nat.cast_le (α:=ℝ) |>.mpr (h.sum_resultant V)
   rw [Nat.cast_sub y,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at a
   simpa only [Nat.cast_sum] using a
#print axioms resPrice
end
section
include h inc
theorem combine (b:Option L→ℝ) (s:ℝ)
    (point:∀x∈places V,
       2*s*(∑i,(4*(valueG w G d g P Q x i:ℝ)+k x i))≤
       8*((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ)+b x+
         s^2*(∑i,∑j,depth w G d g P Q k x i j)):
    2*s*(4*massV G d Q+massK V k)≤
       8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈places V,b x)+
         s^2*(2*massV G d Q+massK V k+areaD w Q):=by
   have p:=Finset.sum_le_sum point
   simp only [Finset.sum_add_distrib,←Finset.mul_sum] at p
   rw [h.totalV V inc] at p
   exact p.trans (add_le_add
     (add_le_add (mul_le_mul_of_nonneg_left (h.resPrice V) (by norm_num)) le_rfl)
     (mul_le_mul_of_nonneg_left (h.diagPrice V inc k) (sq_nonneg _)))
#print axioms combine
end
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L

theorem inject:Function.Injective (emb L):=
  (algebraMap (FractionRing L[X]) E).injective.comp
    (IsFractionRing.injective L[X] (FractionRing L[X]))

theorem inj0 {p:L[X]} (pn:p≠0):ι p≠0:=by
  intro e;exact pn (inject (e.trans (map_zero _).symm))

variable (m:Measure L)

def richV (x:E) (t:ℝ):Prop:=x=0∨t≤ m.val x

namespace richV
variable {m} {x y:Ext L} {t u:ℝ}
theorem mono (h:richV m x t) (e:u≤ t):richV m x u:=
  Or.imp id (le_trans e) h

theorem val (h:richV m x t) (xn:x≠0):t≤ m.val x:=h.resolve_left xn

theorem mul (h:richV m x t) (k:richV m y u):richV m (x*y) (t+u):=by
  by_cases a:x=0
  · exact Or.inl (by simp [a])
  by_cases b:y=0
  · exact Or.inl (by simp [b])
  exact Or.inr (by rw [m.prod a b];exact add_le_add (h.val a) (k.val b))

theorem dot (h:richV m x 0) (k:richV m y u):richV m (x*y) u:=
  (h.mul k).mono (by linarith)

theorem add (h:richV m x t) (k:richV m y t):richV m (x+y) t:=m.add h k

theorem sub (h:richV m x t) (k:richV m y t):richV m (x-y) t:=by
  rw [sub_eq_add_neg,CharTwo.neg_eq];exact h.add k

theorem pol (m:Measure L) (p:L[X]):richV m (ι p) 0:=by
  by_cases a:p=0
  · left;simp [a]
  right;rw [m.pol a];positivity

theorem one (m:Measure L):m.val 1=0:=by
  have h:=m.prod (u:=1) (v:=1) one_ne_zero one_ne_zero
  rw [mul_one] at h;linarith

theorem pow (h:richV m x t) (n:ℕ):richV m (x^n) (n*t):=by
  induction n with
  | zero=>right;simp [one m]
  | succ n ih=>
    rw [pow_succ]
    exact (ih.mul h).mono (by push_cast;linarith)

theorem sum {I:Type} {f:I→ E} (s:Finset I) (h:∀i∈s,richV m (f i) t):
    richV m (∑i∈s,f i) t:=by
  induction s using Finset.induction_on with
  | empty=>left;simp
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi=>h i (by simp [hi]))

theorem pow_val (m:Measure L) {x:E} (xn:x≠0) (n:ℕ):
    m.val (x^n)=n*m.val x:=by
  induction n with
  | zero=>simp [one m]
  | succ n ih=>
    rw [pow_succ,m.prod (pow_ne_zero _ xn) xn,ih]
    push_cast;ring

theorem prod_val {I:Type} (m:Measure L) {f:I→ E} (s:Finset I) (h:∀i∈s,f i≠0):
    m.val (∏i∈s,f i)=∑i∈s,m.val (f i):=by
  induction s using Finset.induction_on with
  | empty=>simp [one m]
  | @insert a s ha ih=>
    have h': ∀i∈s,f i≠0:=fun i hi=>h i (by simp [hi])
    rw [Finset.prod_insert ha,Finset.sum_insert ha,m.prod (h a (by simp))
      (Finset.prod_ne_zero_iff.mpr h'),ih h']

theorem strict (m:Measure L) {x y:E} (xn:x≠0) (h:richV m y t) (less:m.val x< t):
    x+y≠0∧m.val (x+y)=m.val x:=by
  have nz:x+y≠0:=by
    intro e
    have q:=add_eq_zero_iff_eq_neg.mp e
    rw [CharTwo.neg_eq] at q
    subst y;exact not_lt.mpr (h.resolve_left xn) less
  refine ⟨nz,le_antisymm ?_ (((show richV m x (m.val x) from Or.inr le_rfl).add
      (h.mono less.le)).val nz)⟩
  by_contra! h'
  have e:=richV.sub (show richV m (x+y) (min (m.val (x+y)) t) from Or.inr (min_le_left _ _))
      (h.mono (min_le_right _ _))
  rw [add_sub_cancel_right] at e
  exact not_lt.mpr (e.val xn) (lt_min h' less)
end richV

structure Pair (m:Measure L) where
  x:E
  y:E
  okx:richV m x 0
  oky:richV m y 0
  unit:(x≠0∧m.val x=0)∨(y≠0∧m.val y=0)

namespace Pair
variable {m}
def det (a b:Pair m):E:=a.x*b.y-a.y*b.x
theorem ok (a b:Pair m):richV m (a.det b) 0:=
  (a.okx.dot b.oky).sub (a.oky.dot b.okx)
theorem sym (a b:Pair m):a.det b=b.det a:=by
  simp only [det,sub_eq_add_neg,CharTwo.neg_eq];ring
theorem self (a:Pair m):a.det a=0:=by unfold det;ring
theorem cross (a b c:Pair m) {t:ℝ} (ab:richV m (a.det b) t)
    (bc:richV m (b.det c) t):richV m (a.det c) t:=by
  have aux {x:E} (xn:x≠0) (xe:m.val x=0) (h:richV m (x*a.det c) t):
      richV m (a.det c) t:=by
    rcases eq_or_ne (a.det c) 0 with q|q
    · exact Or.inl q
    right
    simpa [m.prod xn q,xe] using h.resolve_left (mul_ne_zero xn q)
  rcases b.unit with ⟨xn,xe⟩|⟨yn,ye⟩
  · apply aux xn xe
    rw [show b.x*a.det c=a.x*b.det c+c.x*a.det b by unfold det;ring]
    exact (a.okx.dot bc).add (c.okx.dot ab)
  · apply aux yn ye
    rw [show b.y*a.det c=a.y*b.det c+c.y*a.det b by unfold det;ring]
    exact (a.oky.dot bc).add (c.oky.dot ab)
end Pair
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
