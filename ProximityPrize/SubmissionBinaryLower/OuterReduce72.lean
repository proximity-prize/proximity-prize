import ProximityPrize.SubmissionBinaryLower.HybridTests71
import ProximityPrize.SubmissionBinaryLower.BinPack17
set_option linter.all false
set_option Elab.async false
section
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
theorem uDzU {s m M k J r q T T1:ℕ} (hr:1≤r)
    (f:LP) (hk:twOrdGE f k) (he:∃a b,a+b=k∧twCoeff f a b≠0)
    (hf:r<s → f.coeff 0≠0 ∧ ∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:Pick m (M-k) (s-1) r (J-5) q T→K)
    (hc:twOrdGE (0-f*evalV (includeV v)) M ∧
      ∀ _ : r<s, ∀i,i≤J → Bounds ((0-f*evalV (includeV v)).coeff i) (r+2*i) J T1) : v=0:=by
  let c:=decode (localWidth q T) (includeV v)
  have hprod:=uxQ (u3K (A:=Polynomial K) M) hc.1
  rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
  have hz:twOrdGE (multiplier c) (M-k):=by
    by_cases le:k≤M
    · by_contra hn
      have bad:=uAGt hk he hn
      rw [Nat.add_sub_cancel' le] at bad
      exact bad hprod
    · rw [show M-k=0 by omega]
      exact unY _
  apply uCOA
  refine uBUp (J:=J-5) hr c (uAhN v) hz ?_
  intro i hi
  by_cases h:r<s
  · refine uDa9 (hf h).1 (hf h).2 i ?_
    intro j hj
    have b:=hc.2 h j (by omega)
    have hzero:Bounds (0:Fibre K) (r+2*j) J T1:=(in_box _ _ _ _).mp (Submodule.zero_mem _)
    have cb:=hzero.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Fibre K)] at cb
    exact cb.slope
  · have bv:Series (multiplier c) r (J-5) T:=by
      apply uAi9
      intro j hn
      have le:j.1.1+j.1.2.1≤s-1:=((ujg _ _ _ _ _ _).mp j.2).1
      have bd:=u0F (fun e:LocalBasisIdx m (s-1) => q*localWeight e.1)
        T (includeV v) j hn
      exact ⟨by omega,(uAhN v j hn).2,(Nat.le_add_right _ _).trans bd⟩
    exact (bv i).slope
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
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb (h:m≤n) (i:LocalBasisIdx m s):LocalBasisIdx n s:=
  ⟨i.1,by
    obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
    exact (ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩

def restrictV (h:m≤n) (v:Seeds n s q T → K) : Seeds m s q T → K :=
  fun a=>v ⟨emb h a.1,a.2⟩

theorem trim (h:m≤n) (v:Seeds n s q T→K) :
    twOrdGE (evalV v - evalV (restrictV h v)) m := by
  let a:=decode (localWidth q T) v
  let B:Finset (LocalBasisIdx n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:LocalBasisIdx n s):LP:=locC (a i)*udE i.1
  have sub:evalV (restrictV h v)=∑i∈B,f i:=by
    change multiplier (decode (localWidth q T) (restrictV h v))=_
    unfold multiplier
    apply Finset.sum_bij (fun i _=>emb h i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
    · intro i _ j _ he
      exact Subtype.ext (congrArg (fun x:LocalBasisIdx n s => x.val) he)
    · intro i hi
      obtain ⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
      have mem:i.1∈uvv m s :=
        (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp hi).2,hw⟩
      exact ⟨⟨i.1,mem⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rfl
  rw[sub]
  let c (i:LocalBasisIdx n s):K[X]:= if depth i.1<m then 0 else a i
  have eq:evalV v - ∑i∈B,f i=multiplier c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B multiplier
    rw [Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:depth i.1<m <;> simp [c,f,hi,locC]
  rw[eq]
  exact uBAF c (fun i hh=>le_of_not_gt fun hz=>hh (if_pos hz))

theorem uDyq {M k:ℕ} (h:M≤n) (v:Seeds (n-k) s q T→K)
    (G F:LP) (ho:twOrdGE F k) (hp:twOrdGE (G-F*evalV v) M) :
    twOrdGE (G-F*evalV (restrictV (Nat.sub_le_sub_right h k) v)) M := by
  have hm:=u1J (show M≤k+(M-k) by omega)
    (ulc ho (trim (Nat.sub_le_sub_right h k) v))
  have hc:=uwI hp hm
  rw [mul_sub,sub_add_sub_cancel] at hc
  exact hc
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
theorem uBPQ {K:Type} [Field K] {w W s J:ℕ}
    (hw:0<w) (c:KerDIdx w W s→K[X])
    (hc:totalDegree (∑e,cC (c e)*ucS e.1)≤J) :
    ∀e,c e≠0 → uck.grade e.1≤J:=by
  intro e hn
  by_contra h
  unfold uck.grade at h
  have he:=upw.mp hc e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
  apply hn
  rw[←coord_sum hw c e]
  simp only[coord,he,coeff_zero]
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
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X

def cf (g:P) (r y:ℕ):B := (g.coeff r).coeff y
def head (f:P):B := cf f 0 5
def truncY (g:P) (n:ℕ):P :=
  ∑ r ∈ g.support,monomial r (monomial n (cf g r (n+5)))
def step (f g:P) (n:ℕ):P :=
  C (C (head f))*g+f*truncY g n
def reduce (f:P):ℕ→P→P
 | 0,g=>g
 | n+1,g=>reduce f n (step f g n)
def Cap (g:P) (d:ℕ):Prop:=∀r y,d<y→cf g r y=0
structure Five (f:P):Prop where
 inv:contactDeriv f=0
 sl:f.natDegree≤1
 top:head f≠0
 first:Cap f 5
 last: (f.coeff 1).natDegree≤4

variable {f g:P} {n r y:ℕ}

theorem trunc_cf (g:P) (n r:ℕ):(truncY g n).coeff r=monomial n (cf g r (n+5)):=by
 unfold truncY
 rw[finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[coeff_monomial,Finsupp.single_eq_same]
 ·intro j _ h
  rw[coeff_monomial,Finsupp.single_eq_of_ne h.symm]
 ·intro h
  have z:=notMem_support_iff.mp h
  simp[cf,z]

theorem mul_cf (F U:P) (sl:F.natDegree≤1) (r:ℕ) :
  (F*U).coeff r=F.coeff 0*U.coeff r+(if r=0 then 0 else F.coeff 1*U.coeff (r-1)):=by
 have d:F=C (F.coeff 0)+monomial 1 (F.coeff 1):=by
  apply Polynomial.ext;intro i
  rw[coeff_add,coeff_C,coeff_monomial,Finsupp.single_apply]
  by_cases e:i=0
  ·simp [e]
  by_cases o:i=1
  ·simp[o]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[e,o,Ne.symm o]
 conv_lhs => rw[d,add_mul,coeff_add,coeff_C_mul]
 cases r with
 | zero =>simp [coeff_mul,coeff_monomial]
 | succ r=>rw[coeff_monomial_mul];simp

theorem small {R:Type} [CommRing R] {n y:ℕ} (h:y<n) (G:R[X]) (a:R):
 (G*monomial n a).coeff y=0:=by
 rw[coeff_mul];apply Finset.sum_eq_zero
 intro i hi
 rw[coeff_monomial,Finsupp.single_eq_of_ne,mul_zero]
 have u:=Finset.mem_antidiagonal.mp hi;omega

theorem cf_step {f:P} (hf:Five f) (g:P) (n r y:ℕ) :
 cf (step f g n) r y=head f*cf g r y+
   (if y<n then 0 else cf f 0 (y-n)*cf g r (n+5)+
     (if r=0 then 0 else cf f 1 (y-n)*cf g (r-1) (n+5))):=by
 unfold cf step
 rw[coeff_add,coeff_C_mul,mul_cf f _ hf.sl,coeff_add,coeff_C_mul,trunc_cf]
 by_cases hr:r=0
 ·rw[if_pos hr,add_zero,if_pos hr,add_zero]
  by_cases h:y<n
  ·rw[if_pos h,small h]
  rw[if_neg h]
  conv_lhs => arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial]
  rfl
 ·rw[if_neg hr,if_neg hr,trunc_cf,coeff_add]
  by_cases h:y<n
  ·rw[if_pos h,small h,small h,zero_add]
  rw[if_neg h]
  conv_lhs => arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial,coeff_mul_monomial]
  rfl

theorem step_cap {f g:P} (hf:Five f) (hg:Cap g (n+5)):Cap (step f g n) (n+4):=by
 intro r y h
 rw[cf_step hf,if_neg (by omega)]
 have u:cf f 1 (y-n)=0:=coeff_eq_zero_of_natDegree_lt (hf.last.trans_lt (by omega))
 simp only[u,zero_mul,ite_self,add_zero]
 rcases eq_or_lt_of_le (show n+5≤y by omega) with e|e
 ·subst y;rw[show n+5-n=5 by omega];exact CharTwo.add_self_eq_zero _
 rw[hg r y e,hf.first 0 (y-n) (by omega),mul_zero,zero_mul,add_zero]

theorem reduce_cap {f g:P} (hf:Five f) (hg:Cap g (n+4)):Cap (reduce f n g) 4:=by
 induction n generalizing g with
 | zero=>exact hg
 | succ n ih=>exact ih (step_cap hf hg)

theorem reduce_dvd (f g:P) (n:ℕ):
 f∣reduce f n g+(C (C (head f)))^n*g:=by
 induction n generalizing g with
 | zero=>rw[reduce,pow_zero,one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _
 | succ n ih=>
  obtain ⟨h,hh⟩:=ih (step f g n)
  refine ⟨h+C (C (head f))^n*truncY g n,?_⟩
  rw[reduce,mul_add,←hh,step,pow_succ]
  linear_combination -(f*C (C (head f))^n*truncY g n)*CharTwo.two_eq_zero (R:=P)

theorem inv_head {f:P} (hf:Five f) : derivative (head f)=0:=by
 have h:=congrArg (fun p:P=>(p.coeff 0).coeff 5) hf.inv
 simpa [uhv,coeff_dXBi,head,cf] using h

theorem inv_const {p:B} (hp:derivative p=0):
 contactDeriv (C (C p):P)=0:=by
 apply Polynomial.ext;intro r
 apply Polynomial.ext;intro y
 rw[uhv,coeff_add,coeff_dXBi]
 by_cases e:r=0 <;> by_cases d:y=0 <;> by_cases t:r-1=0 <;> simp [coeff_C,hp,e,d,t]

theorem inv_cap {g:P} (hg:Cap g 4):Cap (contactDeriv g) 4:=by
 intro r y hy
 unfold cf
 rw[uhv,coeff_add,coeff_dXBi]
 have u:=hg r y hy
 have t:=hg (r-1) (y+1) (by omega)
 unfold cf at u t
 split <;> simp [u,coeff_derivative,t]

theorem unique {f g:P} (hf:Five f) (h:f∣g) (hg:Cap g 4):g=0:=by
 obtain ⟨u,rfl⟩:=h
 suffices u=0 by rw[this,mul_zero]
 have hl:5≤(f.coeff 0).natDegree:=le_natDegree_of_ne_zero hf.top
 have step : ∀r,(f*u).coeff r=f.coeff 0*u.coeff r→u.coeff r=0:=by
  intro r eq
  by_contra hn
  have hle:((f*u).coeff r).natDegree≤4:=natDegree_le_iff_coeff_eq_zero.mpr (hg r)
  rw[eq,natDegree_mul (ne_zero_of_natDegree_gt (show 0<(f.coeff 0).natDegree by omega)) hn] at hle
  omega
 apply Polynomial.ext;intro r;rw[coeff_zero]
 apply step
 rw[mul_cf f u hf.sl]
 suffices ∀i,u.coeff i=0 by simp[this]
 intro i
 induction i with
 | zero=>apply step;simp[mul_cf f u hf.sl]
 | succ i ih=>apply step;simp[mul_cf f u hf.sl,ih]

theorem reduce_inv {f g:P} {n:ℕ} (hf:Five f) (hg:Cap g (n+4)) (ih:contactDeriv g=0):
 contactDeriv (reduce f n g)=0:=by
 apply unique hf _ (inv_cap (reduce_cap hf hg))
 have ip:contactDeriv (C (C (head f))^n*g)=0:=by
  clear hg
  induction n with
  | zero=>simpa using ih
  | succ n hh=>rw[pow_succ',mul_assoc,urS,hh,inv_const (inv_head hf),zero_mul,mul_zero,add_zero]
 obtain ⟨a,ha⟩:=reduce_dvd f g n
 apply_fun contactDeriv at ha
 rw[u37,ip,add_zero,urS,hf.inv,zero_mul,zero_add] at ha
 exact ⟨_,ha⟩

theorem cf_ext {g h:P} (e:∀r y,cf g r y=cf h r y):g=h:=by
 apply Polynomial.ext;intro r;apply Polynomial.ext;intro y;exact e r y
def remMap (f:P) (hf:Five f) (n:ℕ):P→ₗ[K]P where
 toFun:=reduce f n
 map_add' :=by
  intro g h
  induction n generalizing g h with
  | zero=>rfl
  | succ n ih=>
   have e:step f (g+h) n=step f g n+step f h n:=by
    apply cf_ext;intro r y
    change _=((step f g n+step f h n).coeff r).coeff y
    rw[coeff_add,coeff_add,cf_step hf]
    change _=cf (step _ _ _) r y+cf (step _ _ _) r y
    rw[cf_step hf,cf_step hf]
    unfold cf
    simp only[coeff_add]
    split_ifs <;> ring
   rw[reduce,e,ih];rfl
 map_smul' :=by
  intro a g
  simp only[RingHom.id_apply]
  induction n generalizing g with
  | zero=>rfl
  | succ n ih=>
   have e:step f (a • g) n=a • step f g n:=by
    apply cf_ext;intro r y
    have sm (p:P) (r y:ℕ):cf (a • p) r y=a • cf p r y:=by simp [cf]
    rw[sm,cf_step hf,cf_step hf]
    simp only[sm,mul_smul_comm,smul_add]
    split_ifs <;> simp
   rw[reduce,e,ih];rfl

theorem high {f g:P} {h:B} {s:ℕ} (hf:Five f) (div:∀y,h∣cf f 1 y)
 (hs:g.natDegree≤s) (n r y:ℕ):
 h^(r-s)∣cf (reduce f n g) r y:=by
 have ih:∀ (n:ℕ) (g:P), (∀ r y,h^(r-s)∣cf g r y)→∀r y,h^(r-s)∣cf (reduce f n g) r y:=by
  intro n
  induction n with
  | zero=>exact fun g hg=>hg
  | succ n ih=>
   intro g hg
   rw[reduce];apply ih;intro r y
   by_cases e:r≤s
   ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
   rw[cf_step hf]
   refine dvd_add (dvd_mul_of_dvd_right (hg r y) _) ?_
   split
   ·exact dvd_zero _
   rw[if_neg (by omega)]
   refine dvd_add (dvd_mul_of_dvd_right (hg _ _) _) ?_
   rw[show r-s=(r-1-s)+1 by omega,pow_succ']
   exact mul_dvd_mul (div _) (hg _ _)
 apply ih
 intro r y
 obtain e|e:=le_or_gt r s
 ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
 simp [cf,coeff_eq_zero_of_natDegree_lt (hs.trans_lt e)]
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
