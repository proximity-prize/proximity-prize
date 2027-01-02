import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import Mathlib.Algebra.BigOperators.Intervals
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.BE
section
open Polynomial ubi ubw sY
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
local notation "PP" R=>Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
noncomputable def aGD (d:ℕ)(P:PP R):PP R:=
 homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))
lemma uto(d k j:ℕ)(P:PP R):
  ((aGD d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0:=by
 unfold aGD
 rw[fte]
 split_ifs with h
 ·simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw[Finset.sum_eq_single k]
  ·simp[show d-k=j by omega]
  ·intro i _ b
   simp[b]
  ·intro a
   exact False.elim (a (Finset.mem_range.mpr oQ))
 ·rfl
lemma u2e(d:ℕ)(P:PP R):avb d (aGD d P):=
 efB _ _
lemma egD{P:PP R}{d:ℕ}(h:avb d P):
  aGD d P=P:=by
 ext k j
 rw[uto]
 split_ifs with e
 ·rfl
 ·exact(h k j e).symm
lemma cQM(P:PP R)(T:ℕ)
  (bound: ∀ k j,k+j> T->(P.coeff k).coeff j=0):
  (∑ d∈Finset.range (T+1),aGD d P)=P:=by
 ext k j
 simp only[finsetSum_coeff,uto]
 by_cases h:k+j<=T
 ·rw[Finset.sum_eq_single (k+j)]
  ·simp
  ·intro i _ c
   simp[Ne.symm c]
  ·intro b
   exact False.elim (b (Finset.mem_range.mpr oQ))
 ·rw[bound k j oQ]
  apply Finset.sum_eq_zero
  intro d a
  have e:d<=T:=Nat.lt_succ_iff.mp (Finset.mem_range.mp a)
  simp[show k+j≠d by omega]
end Ring
section b0w
variable {K:Type*} [CommRing K]
lemma mba(P:ContactPoly K)(d:ℕ):
  contactDeriv (aGD d P)=aGD d (contactDeriv P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rw[uto]
 cases k with
 | zero=>
  simp only[uhv,ite_true,add_zero,coeff_dXBi,uto,zero_add]
  split_ifs<;>simp[*]
 | succ k=>
  simp only[uhv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
   coeff_add,coeff_dXBi,coeff_derivative,uto]
  have e:k+(j+1)=d↔k+1+j=d:=by omega
  by_cases h:k+1+j=d
  ·have a:=e.mpr h
   rw[if_pos h,if_pos h,if_pos a]
  ·have a: ¬ k+(j+1)=d:=fun b=>h (e.mp b)
   rw[if_neg h,if_neg h,if_neg a,derivative_zero,zero_mul,add_zero]
lemma mbd(w:ℕ)(P:ContactPoly K)(d:ℕ):
  wdeg w (aGD d P)<=wdeg w P:=by
 apply(ug4 _ _ _).mpr
 intro k j i a
 apply(ug4 _ _ _).mp le_rfl k j i
 rw[uto] at a
 split_ifs at a
 ·exact a
 ·exact(a (coeff_zero i)).elim
lemma mbc(P:ContactPoly K)(d:ℕ):
  (aGD d P).natDegree<=P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k a
 ext j
 rw[uto,coeff_eq_zero_of_natDegree_lt a,coeff_zero]
 simp
end b0w
end
section
open Polynomial ubi ubw
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
local notation "PP" R=>Polynomial (Polynomial R)
local notation (priority:=high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
lemma egC{P:PP R}{d:ℕ}(h:avb d P)(e:ℕ):
  aGD e P=if e=d then P else 0:=by
 by_cases b:e=d
 ·subst e
  rw[if_pos rfl,egD h]
 ·rw[if_neg b]
  ext k j
  rw[uto]
  split_ifs with a
  ·rw[h k j oQ]
   simp
  ·simp
lemma fuB{ι:Type*}(S:Finset ι)(f:ι->PP R)(d:ℕ):
  aGD d (∑ i∈S,f i)=∑ i∈S,aGD d (f i):=by
 ext k j
 by_cases h:k+j=d<;>simp[uto,finsetSum_coeff,h]
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
end
section
open scoped Classical BigOperators
section
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
def grade(e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+(2*e.2.2.1+e.2.1)
end
section
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
def jS(J d:ℕ):ℕ:=d-J
def tax(w t J d:ℕ):ℕ:=jS J d*(w-1+t)
abbrev fRH(w W s J t d:ℕ):=
 KerDIdx w (W-tax w t J d) (s-jS J d)
end
end
end
section
open Polynomial ubi ubw sY
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
def jRo(w W s J t d:ℕ)(e:fRH w W s J t d):Prop:=
 grade e.val=d-jS J d/\tax w t J d<=W/\jS J d<=s
abbrev bYY(w W s J t:ℕ):=
 Σ d:Fin (W+1),{e:fRH w W s J t d.val // jRo w W s J t d.val e}
noncomputable instance (w W s J t:ℕ):Fintype (bYY w W s J t):=inferInstance
end
end ProximityPrize.SubmissionBinaryLower.BE
end
section
namespace ProximityPrize.SubmissionBinaryLower.urJ
open Polynomial ubi ubw
open uck ucz LA
open Sc ug8
set_option maxHeartbeats 1800000
variable {K Reg Bad V:Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
variable {w W s q T:ℕ}
abbrev iUL(d c:Type*)(s m b J T H:ℕ):=
 (d×DG.acV m s b J (T+s*H)) ⊕
  (Σ _i:c,Σ a:Fin b, ↥(bHm s J T H a.val))
variable (F:ContactPoly (Polynomial K))(rx:Reg->K)(ry:Reg->K[X])
variable (bx:Bad->K)(byv:Bad->K[X])(bf:Bad->(Nu K)[X])(a L:Bad->Nu K)
variable (m b J H:ℕ)(d:Bad->ℕ)
end urJ
namespace le7
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open dgW LA Sc
open ug8 ukL umH urJ
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K I R B:Type*} [Field K] [CharP K 2] [Fintype I] [Fintype R] [Fintype B]
variable {w W WF s q T H:ℕ}
end le7
namespace Sf
open ubi ubw ukq
open scoped BigOperators
set_option maxHeartbeats 1600000
def tri(n:ℕ):=(Finset.range n).biUnion fun a=>(Finset.range (n-a)).image fun b=>(a,b)
private lemma wb(n:ℕ):(∑ i∈Finset.range n,2*i)=n*(n-1):=by
 rw[<-Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
private lemma wd(n:ℕ):
  3*(∑ a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b)+n=n^3:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ']
  simp only[Nat.add_sub_add_right,Nat.sub_zero,wb (n+1),Nat.add_sub_cancel]
  nlinarith only[ih]
lemma iZg(n j:ℕ):
  (∑ p∈tri n,(j+2*p.2))=j*(n*(n+1)/2)+(n^3-n)/3:=by
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,show (tri n).card=n*(n+1)/2 from erT n,mul_comm _ j]
 congr 1
 unfold tri
 rw[Finset.sum_biUnion]
 ·trans∑a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b
  ·apply Finset.sum_congr rfl;intro a _
   rw[Finset.sum_image (by intro x _ y _ h;exact(Prod.mk.inj h).2)]
  ·have f:=wd n;omega
 ·intro a _ b _ h
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  rintro u c d
  obtain⟨p,_,rfl⟩:=Finset.mem_image.mp c
  obtain⟨r,_,e⟩:=Finset.mem_image.mp d
  exact h (Prod.mk.inj e).1.symm
def basic(q n:ℕ):=q*(n*(n+1)/2)+(n^3-n)/3
def high(q n k:ℕ):=n*(k*(q+2)+k*(k-1)/2)+k*(n*(n-1))
lemma iM7(q n a:ℕ):
  (∑ j∈Finset.Ico 2 a,∑ b∈Finset.range n,(q+j+2*b))=high q n (a-2):=by
 rw[Finset.sum_Ico_eq_sum_range]
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,wb]
 simp[high,Finset.sum_const,smul_eq_mul,<-Finset.mul_sum,Finset.sum_range_id]
<;>ring_nf
 rw[<- Finset.mul_sum,Finset.sum_range_id]
def tH(m s:ℕ):=
 ∑ q∈Finset.range (min (s+1) m),
  let n:=m-q
  basic q n+(if q+1<=s then basic (q+1) n else 0) +
   (if q+2<=s then high q n (s-q+1-2) else 0)
lemma ego(m s:ℕ):(∑ i:IL m s,akE i.1)=tH m s:=by
 rw[Finset.sum_coe_sort]
 unfold uvv tH
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl
  intro q M
  have L:q < min (s+1) m:=Finset.mem_range.mp M
  let n:=m-q
  let y:=(Finset.range n).biUnion fun a=>(Finset.range (n-a)).image fun b=>(a,b)
  let p:=y.image fun o=>(q,0,o.1,o.2)
  let r:=if q+1<=s then y.image fun o=>(q,1,o.1,o.2) else ∅
  let z:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=>(Finset.range n).image fun b=>(q,j,0,b)
   else ∅
  have B:Disjoint p r:=by
   rw[Finset.disjoint_left];intro x f c
   simp only[p,Finset.mem_image] at f;rcases f with ⟨_,_,rfl⟩
   dsimp[r] at c;split_ifs at c with h
   ·simp only[Finset.mem_image] at c;rcases c with ⟨_,_,t⟩;simp at t
   ·simp at c
  have v:Disjoint (p∪r) z:=by
   rw[Finset.disjoint_left];intro x C d
   dsimp[z] at d;split_ifs at d with h
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at d
    rcases d with ⟨j,P,_,_,rfl⟩
    rcases Finset.mem_union.mp C with f | c
    ·simp only[p,Finset.mem_image] at f;rcases f with ⟨_,_,t⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj t).2).1.symm;omega
    ·dsimp[r] at c;split_ifs at c with k
     ·simp only[Finset.mem_image] at c;rcases c with ⟨_,_,t⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj t).2).1.symm;omega
     ·simp at c
   ·simp at d
  change (∑ x∈p∪r∪z,akE x)=_
  rw[Finset.sum_union v,Finset.sum_union B]
  have g (j:ℕ):(∑ e∈y.image (fun o=>(q,j,o.1,o.2)),akE e)=basic (q+j) n:=by
   rw[Finset.sum_image]
   ·exact iZg n (q+j)
   ·intro a _ b _ e
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2
  have D:(∑ e∈p,akE e)=basic q n:=by simpa [p] using g 0
  have E:(∑ e∈r,akE e)=if q+1<=s then basic (q+1) n else 0:=by
   dsimp[r];split_ifs<;>simp[g]
  have G:(∑ e∈z,akE e)=if q+2<=s then high q n (s-q+1-2) else 0:=by
   dsimp[z];split_ifs with Q
   ·rw[Finset.sum_biUnion]
    ·trans∑j∈Finset.Ico 2 (s-q+1),∑ b∈Finset.range n,(q+j+2*b)
     ·apply Finset.sum_congr rfl;intro j _
      rw[Finset.sum_image (by intro a _ b _ h;exact(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      rfl
     ·exact iM7 _ _ _
    ·intro R _ S _ w
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x c d
     simp only[Finset.mem_image] at c d
     rcases c with ⟨_,_,rfl⟩;rcases d with ⟨_,_,t⟩
     exact w (Prod.mk.inj (Prod.mk.inj t).2).1.symm
   ·simp
  rw[D,E,G]
 ·intro N _ O _ w
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x c d
  have H:x.1=N:=by
   rcases Finset.mem_union.mp c with u | l
   ·rcases Finset.mem_union.mp u with A | k
    ·simp only[Finset.mem_image] at A;rcases A with ⟨_,_,rfl⟩;rfl
    ·split_ifs at k<;>[skip;simp at k]
     simp only[Finset.mem_image] at k;rcases k with ⟨_,_,rfl⟩;rfl
   ·split_ifs at l<;>[skip;simp at l]
    simp only[Finset.mem_biUnion,Finset.mem_image] at l;rcases l with ⟨_,_,_,_,rfl⟩;rfl
  have J:x.1=O:=by
   rcases Finset.mem_union.mp d with u | l
   ·rcases Finset.mem_union.mp u with A | k
    ·simp only[Finset.mem_image] at A;rcases A with ⟨_,_,rfl⟩;rfl
    ·split_ifs at k<;>[skip;simp at k]
     simp only[Finset.mem_image] at k;rcases k with ⟨_,_,rfl⟩;rfl
   ·split_ifs at l<;>[skip;simp at l]
    simp only[Finset.mem_biUnion,Finset.mem_image] at l;rcases l with ⟨_,_,_,_,rfl⟩;rfl
  exact w (H.symm.trans J)
end ProximityPrize.SubmissionBinaryLower.Sf
section
namespace ProximityPrize.SubmissionBinaryLower.uf4
open ubi ubw uck ucz uf8
open LA urJ DG uoH
open scoped BigOperators
set_option maxHeartbeats 1500000
def cbS(J s m b:ℕ):=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.uf4
end
section
namespace ProximityPrize.SubmissionBinaryLower.lK
open ubi ubw uf8 ucz unw
open urJ Sf uf4
open scoped BigOperators
set_option maxHeartbeats 1800000
def aoK(w W s:ℕ):=cMD w W s+cth w W s
noncomputable section
def cvz(f:ℕ->ℕ)(n:ℕ):ℕ:=
 Nat.rec 0 (fun k a=>Nat.add a (f k)) n
lemma cRI(f:ℕ->ℕ)(n:ℕ): ∑ k∈Finset.range n,f k=cvz f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Finset.sum_range_succ,ih];rfl
lemma u4Q(a b x y:ℕ):
  (if a<=b then x else y)=cond (Nat.ble a b) x y:=by
 by_cases h:a<=b
 ·simp only[h,ite_true,Nat.ble_eq_true_of_le h];rfl
 ·simp only[h,ite_false]
  have:Nat.ble a b=false:=by
   cases e:Nat.ble a b
   ·rfl
   ·exact absurd (Nat.le_of_ble_eq_true e) h
  rw[this];rfl
def eVx(wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE(wY W s:ℕ):ℕ:=
 cvz (fun k=>
  Nat.add (cond (Nat.ble k s) (eVx wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (eVx wY W k 1) 0)) (Nat.add s 1)
lemma aue(wY W s:ℕ):udw wY W s=fmE wY W s:=by
 unfold udw fmE
 rw[cRI]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[u4Q,eVx]
 rfl
lemma lPV(a b c d x:ℕ):
  (if a<=b/\c<=d then x else 0)=cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0:=by
 rw[<- u4Q,<- u4Q]
 by_cases e:a<=b<;>by_cases f:c<=d<;>simp[e,f]
lemma f9u(a b:ℕ):min a b=cond (Nat.ble a b) a b:=by
 rw[<- u4Q];by_cases h:a<=b<;>simp[h]<;>omega
def gOm(wY a r:ℕ):ℕ:=
 Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div a (Nat.mul 2 wY)) 1) (Nat.add (Nat.div a 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div a (Nat.mul 2 wY))) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1)) 2)))
  (Nat.sub (Nat.mul (Nat.mul (Nat.div a (Nat.mul 2 wY)) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div a 2) 1))
   (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div a (Nat.mul 2 wY))) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1))
    (Nat.add (Nat.mul 2 (Nat.div a (Nat.mul 2 wY))) 1)) 3))
def eVz(wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (gOm wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0
def fmY(wY W s:ℕ):ℕ:=
 cvz (fun k=>
  Nat.add (cond (Nat.ble k s) (eVz wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (eVz wY W k 1) 0)) (Nat.add s 1)
lemma i8p(wY W s:ℕ):cMD wY W s=fmY wY W s:=by
 unfold cMD fmY
 rw[cRI]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[u4Q,eVz,gOm,fwT]
 rfl
def eVy(w W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
  (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0
def fmS(w W s:ℕ):ℕ:=
 cvz (fun k=>
  Nat.add (cond (Nat.ble k s) (eVy w W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (eVy w W k 1) 0)) (Nat.add s 1)
lemma i8o(w W s:ℕ):cth w W s=fmS w W s:=by
 unfold unw.cth fmS
 rw[cRI]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[lPV,u4Q,eVy]
 rfl
def fmG(w W s:ℕ):ℕ:=Nat.add (fmY w W s) (fmS w W s)
lemma aAL(w W s:ℕ):aoK w W s=fmG w W s:=by
 unfold aoK fmG
 rw[i8p,i8o];rfl
def fmR(m s:ℕ):ℕ:=
 cvz (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
lemma bAF(m s:ℕ):rankKerD m s=fmR m s:=by
 unfold rankKerD fmR
 rw[f9u,cRI]
 simp only[u4Q]
 rfl
def eyi(q n:ℕ):ℕ:=
 Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def f9t(q n k:ℕ):ℕ:=
 Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
  (Nat.mul k (Nat.mul n (Nat.sub n 1)))
def fmL(m s:ℕ):ℕ:=
 cvz (fun q=>
  Nat.add (Nat.add (eyi q (Nat.sub m q))
   (cond (Nat.ble (Nat.add q 1) s) (eyi (Nat.add q 1) (Nat.sub m q)) 0))
   (cond (Nat.ble (Nat.add q 2) s) (f9t q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
lemma eBD(m s:ℕ):tH m s=fmL m s:=by
 unfold tH fmL
 rw[f9u,cRI]
 simp only[u4Q,basic,high,eyi,f9t,pow_succ,pow_zero,one_mul]
 rfl
lemma oO(m s A B:ℕ)(a:fmR m s=A)(b:fmL m s=B):
  rankKerD m s=A/\tH m s=B:=by
 rw[bAF,eBD];exact⟨a,b⟩
end
def agu(w W s q T:ℕ):ℤ:=
 (udw w W s:ℤ)*(T+1)-(q:ℤ)*aoK w W s
def acu(m s q T:ℕ):ℤ:=
 (rankKerD m s:ℤ)*(T+1)-(q:ℤ)*tH m s
lemma u25(w W s q T:ℕ)(b:1< w)(cap:q*(W/(w-1))<=T+1):
  (Fintype.card (aCU w W s q T):ℤ)=agu w W s q T:=by
 have h:=izo w W s q T b cap
 rw[fsh _ _ _ oQ] at h
 have a:=congrArg (fun n:ℕ=>(n:ℤ)) h
 push_cast at a
 unfold agu aoK
 push_cast
 linarith only[a]
lemma u7k(m s q T:ℕ)(cap:q*(s+2*m)<=T+1):
  (Fintype.card (FC m s q T):ℤ)=acu m s q T:=by
 have h:=iGC m s q T cap
 rw[ego] at h
 have a:=congrArg (fun n:ℕ=>(n:ℤ)) h
 push_cast at a
 unfold acu
 linarith only[a]
end ProximityPrize.SubmissionBinaryLower.lK
end
section
namespace ProximityPrize.SubmissionBinaryLower.fl1
open ubi ubw ukq unw
open Sf lK
open scoped BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.fl1
end
section
namespace ProximityPrize.SubmissionBinaryLower.u9O
open fl1
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*} [Fintype I]
noncomputable def count (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>min (k i) 3=j).card
def ntn(m b k:ℕ):=if k=2 then m else m-b
end ProximityPrize.SubmissionBinaryLower.u9O
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucK uck uf8 ucz
open BE
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
section Map
variable {A B:Type*} [CommRing A] [CommRing B]
noncomputable def bmF (f:A→+*B):ContactPoly A→+*ContactPoly B:=
 mapRingHom (mapRingHom (mapRingHom f))
lemma hBb(f:A→+*B)(P:ContactPoly A):
  bmF f (contactDeriv P)=contactDeriv (bmF f P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 simp only[bmF,coe_mapRingHom,coeff_map,uhv,coeff_add,coeff_dXBi,coeff_derivative,
  map_add,map_mul,map_natCast,map_one]
 cases k with
 | zero=>simp
 | succ k=>
  simp[coeff_derivative]
  rw[<-coeff_map,Polynomial.map_mul]
  congr 2
  simp
end Map
section Seed
variable {K:Type} [Field K] [CharP K 2]
end Seed
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
variable {K:Type} [Field K] [CharP K 2]
variable {w W s:ℕ}
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucz ujb BE sY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L:Type} [Field L] [CharP L 2]{E:Type*} [Fintype E]
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.Hv
open Polynomial ubi ubw ucz ujb
open ueP
open scoped BigOperators Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
end ProximityPrize.SubmissionBinaryLower.Hv
end
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi ubw NQ
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
section Finite
variable {K:Type*} [Field K] [CharP K 2]
def Oi(P:BiPoly K)(m:ℕ):Prop:=
 ∀ i j,i+j< m->(P.coeff j).coeff i=0
noncomputable def afW:BiPoly K→+*BiPoly K:=
 compRingHom (C (X:K[X])*X)
lemma aUF(P:BiPoly K)(j:ℕ):((afW P).coeff j)=(X:K[X])^j*P.coeff j:=by
 change (P.comp (C (X:K[X])*X)).coeff j=_
 rw[comp_C_mul_X_coeff,mul_comm]
lemma upL(P:BiPoly K)(m:ℕ)(b:Oi P m):
  C (X:K[X])^m∣afW P:=by
 rw[<-map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[aUF]
 by_cases a:m<=j
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ a) _
 ·have c:X^(m-j)∣P.coeff j:=X_pow_dvd_iff.mpr
   (fun i d=>b i j oQ)
  rw[show m=j+(m-j) by omega,pow_add]
  exact mul_dvd_mul dvd_rfl c
noncomputable def aim (f h:BiPoly K):BiPoly K:=
 C (X:K[X])*f+X*h
lemma lsg(f h:BiPoly K)(a:K)(j:a≠0)
  (b:h.map (evalRingHom 0)=monomial 4 a)
  (e:Oi (aim f h) 5):
  Oi (aim f h) 5/\¬Oi (aim f h) 6:=by
 refine⟨e,?_⟩
 intro g
 have d:(aim f h).map (evalRingHom 0)=monomial 5 a:=by
  unfold aim
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,b]
  simp only[coe_evalRingHom,eval_X,C_0,zero_mul,zero_add]
  rw[mul_comm,monomial_mul_X]
 have c:=congrArg (fun p:K[X]=>p.coeff 5) d
 simp only[coeff_map,coe_evalRingHom,coeff_monomial_same] at c
 rw[<-coeff_zero_eq_eval_zero,g 0 5 (by decide)] at c
 exact j c.symm
private lemma wh(P:K[X])(x:K):
  X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative:=by
 rw[X_pow_dvd_iff]
 intro j a
 rcases(show j=0\/j=1 by omega) with rfl|rfl
 ·simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero]
 ·rw[coeff_add,coeff_sub]
  have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
   rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
   simp
  rw[e]
  simp[CharTwo.add_self_eq_zero]
lemma unu(P:K[X])(p:BiPoly K)(x y:K):
  (tU x y p).eval (taylor x P-C y)=taylor x (p.eval P):=by
 unfold tU
 rw[eval_comp,eval_add,eval_C,eval_X]
 have e:C y+(taylor x P-C y)=taylor x P:=by ring
 rw[e]
 simp only[taylor_apply]
 have a:=Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P
 simpa only[coe_compRingHom,add_comm] using a
lemma loS{f h:BiPoly K}(P:K[X])(x y:K)
  (a:P.eval x=y)(b:f.eval P=h.eval P*P.derivative)
  (o:Oi (tU x y h) 3)
  (q:Oi (aim (tU x y f) (tU x y h)) 5):
  ∃ Q V W:BiPoly K,
   afW (tU x y h)=C (X:K[X])^3*V /\
   afW (aim (tU x y f) (tU x y h))=C (X:K[X])^5*W /\
   ∃ U:K[X],Q=C U/\X*U=taylor x P-C y /\
    (∀ j,(X^j∣V.eval U/\X^j∣W.eval U)↔X^(j+3)∣taylor x (h.eval P)):=by
 have first:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,a]
 obtain⟨U,u⟩:=X_dvd_iff.mpr (by simpa only[coeff_zero_eq_eval_zero] using first)
 obtain⟨V,v⟩:=upL _ 3 o
 obtain⟨W,k⟩:=upL _ 5 q
 have g:=congrArg (fun p:BiPoly K=>p.eval U) v
 have m:=congrArg (fun p:BiPoly K=>p.eval U) k
 have e:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[afW,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at g
 simp only[afW,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at m
 have c:X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U:=by
  unfold aim at m
  simpa only[eval_add,eval_mul,eval_C,eval_X,unu] using m
 rw[b,taylor_mul,taylor_derivative] at c
 have l:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[<-a]
  exact wh P x
 obtain⟨D,d⟩:=l
 have r:W.eval U=V.eval U*D:=by
  have n:X^5*W.eval U=X^5*(V.eval U*D):=by
   rw[<-c]
   calc
    _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
    _=_:=by rw[g,d];ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) n
 refine⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
 intro j
 constructor
 ·rintro⟨hV,_⟩
  rw[g,show j+3=3+j by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hV
 ·intro z
  have h:X^j∣V.eval U:=by
   rw[g,show j+3=3+j by omega,pow_add] at z
   exact(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
  exact⟨h,by rw[r];exact dvd_mul_of_dvd_left h _⟩
end Finite
end Ew
namespace cOp
open Polynomial ubi ubw ucK uck
open uf8 ucz lK
open scoped BigOperators
set_option maxHeartbeats 1500000
lemma hBv{K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (x:I ↪ K)(y:I->K[X])(O: ∀ i,(y i).natDegree<=1)
  (w W m s A T:ℕ)(N:1< w)(g:W<2*A*m)
  (c:1*(W/(w-1))<=T+1)(d:1*(s+2*m)<=T+1)
  (a:(Fintype.card I:ℤ)*acu m s 1 T<agu w W s 1 T):
  ∃ Q:ContactPoly (Polynomial K),Q≠0/\contactDeriv Q=0 /\
   Q.natDegree<=s/\wdeg w Q<=W/\wYZ 1 Q<=T /\
   ∀ (z:K)(P:K[X])(S:Finset I),P.natDegree<=w->A<=S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->evalContact (ubu Q z) P=0:=by
 classical
 let D (_:I):=m
 let C (_:I):=0
 let f:KerDIdx w 0 0->K[X]:=0
 let n:=primary (W:=W) (s:=s) (q:=1) (T:=T) (H:=0) D C x y f
 let b:=I×FC m s 1 T
 let v:afD K w W s 1 T→ₗ[K] (b->K):=
  LinearMap.pi fun i=>(LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp
   (n.comp (LinearMap.inl K _ _)))
 have o:Fintype.card b<Fintype.card (aCU w W s 1 T):=by
  change Fintype.card (I×FC m s 1 T)<_
  rw[Fintype.card_prod]
  rw[<-u7k m s 1 T d,<-u25 w W s 1 T N c] at a
  exact_mod_cast a
 obtain⟨u,hu,hrows⟩:=cLo v o
 have zero:n (u,0)=0:=by funext i r;exact congrFun hrows (i,r)
 have L:mixed 1 (∑ e,cC (f e)*ucS e.1)<=0:=by
  rw[ujW];simp[f,cC]
 let G:=source 1 T u
 obtain⟨dg,gs,gw,gh⟩:=unI (by omega:0< w) u
 have U:G≠0:=by
  intro R;apply hu
  rw[<-u5N (by omega:0< w) u]
  change uf8.read w W s 1 T G=0
  rw[R];funext j;simp[uf8.read,coord]
 have B (i:I):twOrdGE (localized (x i) (y i) (decode (width 1 T) u)) m:=by
  have h:=uyy D C x y f (by omega:0< w) (Nat.zero_le s) (Nat.zero_le T) O L (u,0) zero i
  have t:localized (x i) (y i) f=0:=by simp[localized,f,locC]
  rw[t,zero_mul,sub_zero (G:=LocalPoly (Polynomial K))] at h
  exact h
 have l:wYZ 1 G<=T:=by
  rw[aQ1]
  intro k j i M
  have h:=(ujW _ _ G).mp gh k j i M
  omega
 refine⟨G,U,dg,gs,gw,l,?_⟩
 intro z P S E J p
 exact uAuM x y oQ g (decode (width 1 T) u) B z P E S J p
end cOp
namespace BE
open ubw
section
open scoped Classical
set_option maxHeartbeats 1500000
def aER(w t J:ℕ)(e:ℕ×ℕ×ℕ×ℕ):ℕ:=
 e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*jS J (grade e)
abbrev fPA(w W s J t:ℕ):=
 {e:KerDIdx w W s // 2*e.val.2.2.1+e.val.2.1<=J/\aER w t J e.val<=W}
private lemma wc(w t J d k r i x:ℕ)
  (b:k+(2*i+r)=d-jS J d):
  aER w t J (k+jS J d,r,i,x)=
   k*(w-1)+r*w+2*i*w+2*x+tax w t J d:=by
 have a:k+jS J d+(2*i+r)=d:=by unfold jS at *;omega
 simp only[aER,grade,a,tax]
 ring
private lemma wg{w W s J t:ℕ}{x y:bYY w W s J t}
  (d:x.1.val=y.1.val)(e:x.2.val.val=y.2.val.val):x=y:=by
 obtain⟨u,x⟩:=x
 obtain⟨v,y⟩:=y
 have a:u=v:=Fin.ext d
 subst v
 exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))
noncomputable def lOF (w W s J t:ℕ)(hw:1< w):
  bYY w W s J t ≃ fPA w W s J t where
 toFun z:=by
  obtain⟨d,e⟩:=z
  obtain⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩:=e
  obtain⟨gd,tw,ss⟩:=h
  change k+(2*i+r)=d.val-jS J d.val at gd
  have ord:2*i+r<=J:=by unfold jS at *;omega
  obtain⟨rr,ks,kw⟩:=(uew _ _ _ oQ _ _ _ _).mp mem
  have cxi:=wc w t J d.val k r i x gd
  have weight:aER w t J (k+jS J d.val,r,i,x)<=W:=by omega
  refine⟨⟨(k+jS J d.val,r,i,x),?_⟩,ord,weight⟩
  apply(uew _ _ _ oQ _ _ _ _).mpr
  refine⟨rr,by omega,?_⟩
  simpa only[aER] using (show (k+jS J d.val)*(w-1)+r*w+2*i*w+2*x<=W by
   have ccL:=weight
   unfold aER at ccL
   dsimp only at ccL
   omega)
 invFun z:=by
  obtain⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  change aER w t J (k,r,i,x)<=W at weight
  let d:=k+(2*i+r)
  let ell:=jS J d
  change 2*i+r<=J at ord
  have ek:ell<=k:=by unfold ell jS d;omega
  have dd:k-ell+(2*i+r)=d-jS J d:=by
   change _=d-ell
   omega
  obtain⟨rr,ks,kw⟩:=(uew _ _ _ oQ _ _ _ _).mp mem
  have dw:d<=W:=by
   have hk:=Nat.mul_le_mul_left k (show 1<=w-1 by omega)
   have hr:=Nat.mul_le_mul_left r (show 1<=w by omega)
   have hi:=Nat.mul_le_mul_left (2*i) (show 1<=w by omega)
   simp only[Nat.mul_one] at *
   change k+(2*i+r)<=W
   omega
  have cxi:=wc w t J d (k-ell) r i x dd
  have ex:k-ell+jS J d=k:=Nat.sub_add_cancel ek
  rw[ex] at cxi
  have tw:tax w t J d<=W:=by omega
  have ss:jS J d<=s:=ek.trans oQ
  have mm:(k-ell,r,i,x)∈ulV w (W-tax w t J d) (s-jS J d):=by
   apply(uew _ _ _ oQ _ _ _ _).mpr
   refine⟨rr,?_,?_⟩
   ·change k-ell+r<=s-ell
    omega
   ·omega
  exact⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
 left_inv z:=by
  obtain⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩:=z
  have e:k+jS J d+(2*i+r)=d:=by
   change k+(2*i+r)=d-jS J d at gd
   unfold jS at *
   omega
  apply wg
  ·exact e
  ·change (k+jS J d-jS J (k+jS J d+(2*i+r)),r,i,x)=(k,r,i,x)
   rw[e,Nat.add_sub_cancel]
 right_inv z:=by
  obtain⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  apply Subtype.ext
  apply Subtype.ext
  change (k-jS J (k+(2*i+r))+jS J (k+(2*i+r)),r,i,x)=(k,r,i,x)
  have ek:jS J (k+(2*i+r))<=k:=by
   change 2*i+r<=J at ord
   unfold jS
   omega
  rw[Nat.sub_add_cancel ek]
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def aSV(w W s J t k r i:ℕ):ℕ:=
 if k+r<=s/\2*i+r<=J/\aER w t J (k,r,i,0)<=W then
  (W-aER w t J (k,r,i,0))/2+1
 else 0
lemma hKk(w W s J t k r i x:ℕ):
  x< aSV w W s J t k r i ↔
   k+r<=s/\2*i+r<=J/\aER w t J (k,r,i,x)<=W:=by
 have e:aER w t J (k,r,i,x)=aER w t J (k,r,i,0)+2*x:=by
  simp[aER,grade]
  omega
 rw[e]
 unfold aSV
 split_ifs with h
 ·obtain⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 ·constructor
  ·intro a
   omega
  ·rintro⟨hs,hj,hw⟩
   exact(h ⟨hs,hj,by omega⟩).elim
abbrev dwV(w W s J t:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (aSV w W s J t k.val r.val i.val)
noncomputable def lOG (w W s J t:ℕ)(hw:1< w):
  fPA w W s J t ≃ dwV w W s J t where
 toFun e:=by
  obtain⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩:=e
  change 2*i+r<=J at hj
  obtain⟨rr,kr,_⟩:=(uew w W s oQ k r i x).mp p
  exact⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
   ⟨x,(hKk w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
 invFun e:=by
  obtain⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩:=e
  have h:x< aSV w W s J t k r i:=hx
  obtain⟨kr,hj,hw'⟩:=(hKk w W s J t k r i x).mp h
  have base:k*(w-1)+r*w+2*i*w+2*x<=W:=by
   unfold aER at hw'
   dsimp only at hw'
   omega
  exact⟨⟨(k,r,i,x),(uew w W s oQ k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
 left_inv:=by
  rintro⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl
 right_inv:=by
  rintro⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
  rfl
end
end BE
namespace BE
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
end
section
set_option maxHeartbeats 1800000
end
end BE
namespace KW
section
open Polynomial ubi ubw
open BE dgZ
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
variable {A:Type*} [CommRing A]
def bGj(P:ContactPoly A)(d:ℕ):Prop:=
 ∀ k j,d< k+j->(P.coeff k).coeff j=0
lemma mMg{P:ContactPoly A}{d e:ℕ}(h:bGj P d)(a:d<=e):
 bGj P e:=fun k j b=>h k j (a.trans_lt b)
private lemma wa(P:ContactPoly A): ∃ d,bGj P d:=by
 refine⟨P.natDegree+fyF P,?_⟩
 intro k j a
 by_contra e
 have c:k<=P.natDegree:=by
  apply le_natDegree_of_ne_zero
  intro z
  exact e (by simp[z])
 have b:=(le_natDegree_of_ne_zero e).trans ((mfe _ _).mp le_rfl k)
 omega
noncomputable def totalDegree (P:ContactPoly A):ℕ:=Nat.find (wa P)
lemma upw{P:ContactPoly A}{d:ℕ}:
  totalDegree P<=d↔bGj P d:=by
 constructor
 ·intro h
  exact mMg (Nat.find_spec (wa P)) h
 ·exact Nat.find_min' (wa P)
lemma hNS(P:ContactPoly A)(n:P≠0):aGD (totalDegree P) P≠0:=by
 intro z
 let d:=totalDegree P
 have b:bGj P d:=(upw).mp le_rfl
 by_cases h:d=0
 ·have e:=cQM P d b
  rw[h,show (0:ℕ)+1=1 by decide,Finset.sum_range_one] at e
  have f:aGD d P=0:=z
  rw[<-h,f] at e
  exact n e.symm
 ·have c:bGj P (d-1):=by
   intro k j o
   by_cases a:d< k+j
   ·exact b _ _ a
   have l:k+j=d:=by omega
   have f:aGD d P=0:=z
   have g:=congrArg (fun Q:ContactPoly A=>(Q.coeff k).coeff j) f
   rw[uto,if_pos l,coeff_zero,coeff_zero] at g
   exact g
  have m:d<=d-1:=upw.mpr c
  omega
lemma lXp(P Q:ContactPoly A)(d e:ℕ)
  (l:bGj P d)(m:bGj Q e):
  aGD (d+e) (P*Q)=aGD d P*aGD e Q:=by
 classical
 have b:=cQM P d l
 have c:=cQM Q e m
 conv_lhs=>rw[<-b,<-c]
 rw[Finset.sum_mul]
 simp_rw[Finset.mul_sum,fuB]
 rw[Finset.sum_eq_single d]
 ·rw[Finset.sum_eq_single e]
  ·exact egD (u7S (u2e d P) (u2e e Q))
  ·intro j f k
   have a:d+e≠d+j:=by omega
   rw[egC (u7S (u2e d P) (u2e j Q)),if_neg a]
  ·simp
 ·intro i g h
  apply Finset.sum_eq_zero
  intro j f
  have n:=Finset.mem_range.mp g
  have o:=Finset.mem_range.mp f
  have a:d+e≠i+j:=by omega
  rw[egC (u7S (u2e i P) (u2e j Q)),if_neg a]
 ·simp
lemma mgG[IsDomain A](P Q:ContactPoly A)(p:P≠0)(q:Q≠0):
  totalDegree P+totalDegree Q<=totalDegree (P*Q):=by
 by_contra! a
 have zero:aGD (totalDegree P+totalDegree Q) (P*Q)=0:=by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rw[uto]
  split_ifs with h
  ·rw[(upw.mp le_rfl) k j (a.trans_le (le_of_eq h.symm)),coeff_zero,coeff_zero]
  ·rw[coeff_zero,coeff_zero]
 rw[lXp P Q _ _ (upw.mp le_rfl) (upw.mp le_rfl)] at zero
 exact(mul_ne_zero (hNS P p) (hNS Q q)) zero
lemma u5n{P:ContactPoly A}{d:ℕ}(h:bGj P d)(k:ℕ)
  (a:P.coeff k≠0):(P.coeff k).natDegree+k<=d:=by
 by_contra! b
 have v:(P.coeff k).coeff (P.coeff k).natDegree≠0:=
  leadingCoeff_ne_zero.mpr a
 exact v (h _ _ oQ)
lemma urD(P:ContactPoly A)
  (d:P.natDegree=1)(c:(P.coeff 0).natDegree<=5)(a:(P.coeff 1).natDegree=4):
  totalDegree P=5:=by
 apply Nat.le_antisymm
 ·apply upw.mpr
  intro k j h
  rcases k with _|(_|k)
  ·exact coeff_eq_zero_of_natDegree_lt (c.trans_lt oQ)
  ·exact coeff_eq_zero_of_natDegree_lt (a.le.trans_lt oQ)
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k+2),coeff_zero]
 ·by_contra! b
  have f:(P.coeff 1).coeff 4≠0:=by
   rw[<-a,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro e
   rw[e,natDegree_zero] at a
   exact(by decide:(0:ℕ)≠4) a
  exact f ((upw.mp le_rfl) 1 4 oQ)
end
section
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev Tg(w W s q T d:ℕ):=
 {i:aCU w W s q T // grade i.1.val<=d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (Tg w W s q T d->K)→ₗ[K](aCU w W s q T->K) where
 toFun u i:=if h:grade i.1.val<=d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i
  let pos:=grade i.1.val<=d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0)=
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i
  let pos:=grade i.1.val<=d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0)=
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (aCU w W s q T->K)→ₗ[K](Tg w W s q T d->K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma djI(w W s q T d:ℕ)(u:Tg w W s q T d->K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:grade i.1.val<=d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private lemma we{w W s q T d:ℕ}(u:Tg w W s q T d->K)
  (e:KerDIdx w W s)(h: ¬grade e.val<=d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have a:(fun t:Fin (width q T e)=>extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:grade e.val<=d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[a,map_zero]
 rfl
private lemma wf{R:Type*} [CommRing R](e:ℕ×ℕ×ℕ×ℕ)(c:e.2.1<2):
  bGj (ucS (A:=R) e) (grade e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at c
 intro l j f
 apply Polynomial.ext
 intro i
 rw[fnU k r b a c,coeff_zero]
 change 2*b+r+k< l+j at f
 by_cases d:r=0
 ·rw[if_pos d]
  have e: ¬ (l=k/\j=2*b/\i=2*a):=by
   rintro⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 ·rw[if_neg d]
  have g:r=1:=by omega
  have e: ¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro(⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
lemma u5o{w W s q T d:ℕ}(b:0< w)(u:Tg w W s q T d->K):
  totalDegree (source q T (extend w W s q T d u))<=d:=by
 apply upw.mpr
 intro k j a
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:grade e.val<=d
 ·simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ b _ _ _ _).mp e.property).1
  rw[wf e.val r k j (h.trans_lt a),mul_zero]
 ·rw[we u e h]
  simp[cC]
lemma iBH[CharP K 2]{w W s q T d:ℕ}(g:0< w)
  (P:ContactPoly (Polynomial K))(b:contactDeriv P=0)(sp:P.natDegree<=s)
  (j:wdeg w P<=W)(a:mixed q P<=T)(k:totalDegree P<=d):
  ∃ u:Tg w W s q T d->K,source q T (extend w W s q T d u)=P:=by
 obtain⟨v,hv⟩:=eh2 g P b sp j a
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if f:grade i.1.val<=d then v i else 0)=v i
  split_ifs with f
  ·rfl
  ·have h:=u5N g v
   rw[hv] at h
   rw[<-congrFun h i]
   unfold uf8.read coord
   have c:d < i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1):=by
    unfold grade at f
    omega
   have e:=(upw.mp k) i.1.val.1 _ c
   rw[e]
   simp
 exact⟨u,by rw[e];exact hv⟩
noncomputable def cOX (F:ContactPoly (Polynomial K))(w W s q T d:ℕ):
  (Tg w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)->K)→ₗ[K]
   (Tg w W s q T d->K):=
 (restrict w W s q T d).comp ((multiples F w W s q T).comp
  (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)))
lemma ehp[CharP K 2](F:ContactPoly (Polynomial K))(w W s q T d:ℕ)
  (k:0< w)(f:Irreducible F)(m:0< F.natDegree)(l:contactDeriv F=0)
  (j:Irreducible (adY F))
  (u:Tg w W s q T d->K)
  (b:u∉LinearMap.range (cOX F w W s q T d)):
  resultant F (source q T (extend w W s q T d u)) F.natDegree s≠0:=by
 let v:=extend w W s q T d u
 let G:=source q T v
 obtain⟨gD,gs,gW,gT⟩:=unI k v
 have n:uf8.read w W s q T G=v:=u5N k v
 have g:G≠0:=by
  intro h
  have x:v=0:=by rw[<-n,h];funext i;simp[uf8.read,coord]
  have t:u=0:=by
   rw[<-djI w W s q T d u]
   change restrict w W s q T d v=0
   rw[x,map_zero]
  exact b (t ▸ Submodule.zero_mem _)
 apply cL7 F G F.natDegree s j rfl m gs g
 rintro⟨c,h⟩
 obtain⟨P,e,pD,ps,pW,pT⟩:=fnm f m g l gD q T w W s gs gW gT ⟨c,h⟩
 have r:P≠0:=right_ne_zero_of_mul (e ▸ g)
 have y:totalDegree P<=d-totalDegree F:=by
  have p:totalDegree G<=d:=u5o k u
  rw[e] at p
  have o:=mgG F P f.ne_zero r
  omega
 obtain⟨a,ea⟩:=iBH k P pD ps pW pT y
 apply b
 refine⟨a,?_⟩
 change restrict w W s q T d
  (uf8.read w W s q T (F*source q (T-mixed q F) (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F) a)))=u
 rw[ea,<-e,n]
 exact djI w W s q T d u
