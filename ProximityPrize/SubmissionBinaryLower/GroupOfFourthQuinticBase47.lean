import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.FourthJetRefund49
import ProximityPrize.SubmissionBinaryLower.FourthJetOutside49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthCellSums47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthGram47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.FourthLayerBudget47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47

section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

def fee (r t u g:K[X]) (v:L) :=
  20*ord v r+9*ord v u+12*ord v t+13*ord v g
def take (r t u g:K[X]) (v:L) :=
  4*ord v r+ord v u+4*ord v t+ord v g
def openAt (r t:K[X]) (v:L) : Prop := zmap v r≠0 ∧ zmap v t≠0

include a
theorem rzero (v:L) (hr:zmap v r≠0) : ord v r=0 ∧ ord v u=0 := by
  have hd:=ord_dvd v (pow_ne_zero _ a.rn) a.ur
  rw [ord_pow v a.rn,ord_zero hr] at hd
  exact ⟨ord_zero hr,by omega⟩

theorem tzero (v:L) (ht:zmap v t≠0) : ord v t=0 ∧ ord v g=0 := by
  have hd:=ord_dvd v a.tn a.gt
  rw [ord_zero ht] at hd
  exact ⟨ord_zero ht,by omega⟩

theorem empty (v:L) (h:openAt r t v) :
    fee r t u g v=0 ∧ take r t u g v=0 ∧ ord v r=0 := by
  obtain ⟨ra,ub⟩:=a.rzero v h.1
  obtain ⟨ta,gb⟩:=a.tzero v h.2
  simp [fee,take,ra,ub,ta,gb]


theorem covered (v:L) (e:¬openAt r t v) :
    fee r t u g v≤ rootMultiplicity v (resultant47 D) ∧
    ∀j∈U,ord v (hval D P S t j)=take r t u g v := by
  have re : rootMultiplicity v (resultant47 D)=ord v D.ResY := by
    unfold resultant47 ord h f
    rw [resultant_map_map]
    rfl
  rw [re]
  unfold fee take
  by_cases hr:zmap v r=0
  · have tn:=((zcop _ _).mp a.rt v).resolve_left (not_not.mpr hr)
    obtain ⟨to',go⟩:=a.tzero v tn
    rw [to',go]
    constructor
    · have h:=ord_dvd v D.ResY_ne_zero a.res
      rw [ord_add v (mul_ne_zero (pow_ne_zero _ a.rn) (pow_ne_zero _ a.un)),
          ord_pow v a.rn,ord_pow v a.un] at h
      omega
    intro i hi
    obtain ⟨M,eq,c⟩:=a.rm _ hi
    have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr hr)
    have n:=a.hn hi
    unfold hval at n ⊢
    rw [eq] at n ⊢
    rw [ord_add _ n,ord_add _ (left_ne_zero_of_mul n),ord_pow v a.rn,ord_zero m] <;> omega
  · have tt:zmap v t=0:=by by_contra ht;exact e ⟨hr,ht⟩
    obtain ⟨ro,uo⟩:=a.rzero v hr
    rw [ro,uo]
    constructor
    · have h:=ord_dvd v D.ResY_ne_zero a.trs
      rw [ord_add v (mul_ne_zero (pow_ne_zero _ a.tn) (pow_ne_zero _ a.gn)),
          ord_pow v a.tn,ord_pow v a.gn] at h
      omega
    intro i hi
    obtain ⟨M,eq,c⟩:=a.tm _ hi
    have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr tt)
    have n:=a.hn hi
    unfold hval at n ⊢
    rw [eq] at n ⊢
    rw [ord_add _ n,ord_add _ (left_ne_zero_of_mul n),ord_pow v a.tn,ord_zero m] <;> omega

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

def pilot (D:KerD45Data) (t:K[X]) (i:I) :=
  flag (D.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0)

theorem pilot_sum (D:KerD45Data) (t:K[X]) :
    (∑i,pilot D t i)=Tloss47 D t := by
  unfold pilot Tloss47
  exact flag_sum _


def gain49 (D:KerD45Data) (r t u:K[X]) (v:L) :=
  17766125*(refund49 D r (t^2*u) v-(ord v u+9*ord v t))

private theorem re49 (D:KerD45Data) (v:L) :
    rootMultiplicity v (resultant47 D)=ord v D.ResY := by
  unfold resultant47 ord h f
  rw [resultant_map_map]
  rfl

theorem on_grid49 (D:KerD45Data) (r t u:K[X]) (i:I):
    gain49 D r t u (x i)≤ Jet49.bump (rootMultiplicity (x i) (resultant47 D)) (D.k i):=by
  have node:=square_polar_order_locator (x i) ⟨i,rfl⟩
  rw [extended_polynomial_order] at node
  have lo:=terminal_allowance_at (D:=D) (x:=x i) (j:=i) rfl
  unfold gain49 refund49 Jet49.bump
  rw [re49,lo]
  unfold ord ι
  split_ifs <;> omega

theorem off_grid49 (D:KerD45Data) (r t u:K[X]) (v:L):
    gain49 D r t u v≤ Jet49.bonus (rootMultiplicity v (resultant47 D)):=by
  unfold gain49 refund49 Jet49.bonus
  rw [re49]
  unfold ord ι
  omega

include a
theorem covered_fee49 (v:L)
    (e:fee r t u g v≤ rootMultiplicity v (resultant47 D)):
    gain49 D r t u v+9425^2*fee r t u g v≤9425^2*rootMultiplicity v (resultant47 D):=by
  have pole:=ord_add v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un)
  rw [ord_pow v a.tn] at pole
  have tg:=ord_dvd v a.tn a.gt
  unfold gain49 refund49
  rw [re49] at e ⊢
  unfold fee at e ⊢
  unfold ord ι at *
  omega

theorem finite_grid47 (ct:ChartNative47 D) (i:I) (cap:D.k i≤3) :
    ∃ (d:Slot47) (c:ℕ),
    d.d.cost+gain49 D r t u (x i)+9425^2*fee r t u g (x i)+3104700318*zero D i+1214000000*one D i+2783000000*pilot D t i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c ∧
    (i∈regular D → [y D i]∈d.d.keys ∧ ∀j∈U,
      (70531:ℤ)^2 ≤ d.value j [y D i]*d.value j [y D i]+4106200000*(getFit D P S t j i:ℤ)) ∧
    (∀j∈U,9425*ord (x i) (hval D P S t j)+42256*getFit D P S t j i+10619*three D i+c ≤
       d.credit j+9425*take r t u g (x i) ∧
       d.cnt j j+2*getFit D P S t j i ≤ ord (x i) (hval D P S t j)+4*(zero D i+one D i)) ∧
    (∀j∈U,∀k∈U,j≠k→ d.cnt j k+ord (x i) r≤ ord (x i) (dif P S j k)) := by
  have zx (p:K[X]) : zmap (x i) p=ι (p.eval (BinaryIRSProfile.domain i)):=eval_map_apply ι _
  have rn:zmap (x i) r≠0:=by rw [zx];exact (map_ne_zero_iff ι ι.injective).mpr (grid_unit47 a.rc i)
  by_cases tn:t.eval (BinaryIRSProfile.domain i)≠0
  · have tt:zmap (x i) t≠0:=by rw [zx];exact (map_ne_zero_iff ι ι.injective).mpr tn
    obtain ⟨f0,g0,h0⟩:=a.empty (x i) ⟨rn,tt⟩
    simp only [f0,g0,h0,mul_zero,add_zero]
    simp only [show pilot D t i=0 by simp [pilot,flag,tn],mul_zero,add_zero]
    obtain ⟨d,c,b,m,e,p⟩:=a.at_grid ct i cap tn
    exact ⟨d,c,by have :=on_grid49 D r t u i; omega,m,e,p⟩
  · have ht:¬openAt r t (x i):=by intro hu;apply hu.2;rw [zx,not_not.mp tn,map_zero]
    have low:D.k i≤1:=Nat.le_of_not_gt fun h=>tn (a.clear i h)
    obtain ⟨fee0,cm⟩:=a.covered (x i) ht
    have th:three D i=0:=by unfold three flag;split_ifs <;> omega
    refine ⟨Slot47.blank,0,?_,?_,?_,?_⟩
    · have h:=a.covered_fee49 _ fee0
      rw [Slot47.blank_cost,th]
      unfold zero one pilot flag
      have:=not_not.mp tn
      split_ifs <;> omega
    · intro reg
      have :=(Finset.mem_filter.mp reg).2
      omega
    · intro j hj
      have get:getFit D P S t j i=0:=by simp [getFit,fitsProjective47,tn,flag]
      rw [get,th,Slot47.blank_cnt,Slot47.blank_credit,cm j hj]
      omega
    · intro j hj k hk ne
      rw [Slot47.blank_cnt,ord_zero rn,zero_add]
      exact Nat.zero_le _

theorem finite_out47 (ct:ChartNative47 D) (v:L) :
    ∃d:Slot47,d.d.cost+gain49 D r t u v+9425^2*fee r t u g v≤9425^2*rootMultiplicity v (resultant47 D) ∧
      (∀i∈U,9425*ord v (hval D P S t i)≤ d.credit i+9425*take r t u g v ∧
        d.cnt i i≤ ord v (hval D P S t i)) ∧
      (∀i∈U,∀j∈U,i≠j→ d.cnt i j+ord v r≤ ord v (dif P S i j)) := by
  by_cases h:openAt r t v
  · obtain ⟨f0,g0,h0⟩:=a.empty v h
    simp only [f0,g0,h0,mul_zero,add_zero]
    obtain ⟨d,b,e,p⟩:=a.outside49 ct v h.2
    exact ⟨d,by have :=off_grid49 D r t u v; omega,e,p⟩
  obtain ⟨fee0,cm⟩:=a.covered v h
  refine ⟨Slot47.blank,?_,?_,?_⟩
  · rw [Slot47.blank_cost,zero_add]
    exact a.covered_fee49 _ fee0
  · intro j hj
    rw [Slot47.blank_cnt,Slot47.blank_credit,cm j hj]
    omega
  · intro j hj k hk ne
    rw [Slot47.blank_cnt,zero_add]
    exact ord_dvd v (a.dn hj hk ne) (a.pair j hj k hk ne).2

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

def InfReady (D:KerD45Data) (ix:ℕ) : Prop :=
  ∀ c:K[X],c≠0 →
    (∀p:L[X],p.natDegree≤1048575+ix+c.natDegree →
      ((H47 D c).eval p).natDegree≤ H D+4*(ix+c.natDegree)) ∧
    ∃ (d:Deck L) (v:ℕ),v≤4*ix+HeightSlack47 D ix ∧
      d.cost+9*9425^2*v≤9425^2*(R D+20*ix-(resultant47 D).natDegree) ∧
      ∀ p:L[X],p.natDegree≤1048575+ix+c.natDegree →
        (H47 D c).eval p≠0 → (F47 D c).eval p=(H47 D c).eval p*p.derivative →
        let m:=H D+4*(ix+c.natDegree)-((H47 D c).eval p).natDegree
        9425*m≤ d.reward (reflect (1048575+ix+c.natDegree) p)+9425*v ∧
        d.count (reflect (1048575+ix+c.natDegree) p)≤ m

def heightH (D:KerD45Data) (S:K→ K[X]) (t:K[X]) (ix:ℕ) (j:K):=
  H D+4*cover S t ix j

include a
theorem inf_pair {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j)
    {c:K[X]} (cn:c≠0) {z w:L[X]}
    (ez:z*(S i*t).map ι=c.map ι*(P i).map ι)
    (ew:w*(S j*t).map ι=c.map ι*(P j).map ι)
    (dz:z.natDegree≤1048575+ix+c.natDegree) (dw:w.natDegree≤1048575+ix+c.natDegree)
    (l:ℕ) (dv:X^l∣reflect (1048575+ix+c.natDegree) z-reflect (1048575+ix+c.natDegree) w) :
    l≤ width S t ix i j-(dif P S i j).natDegree := by
  let k:=1048575+ix+c.natDegree
  have pn:=mapped (a.dn hi hj ne)
  have nn:=mul_ne_zero (mapped cn) pn
  have eq:c.map ι*(dif P S i j).map ι=(z-w)*((S i).map ι*(S j).map ι*t.map ι) := by
    rw [dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
    rw [Polynomial.map_mul] at ez ew
    rw [CharTwo.sub_eq_add]
    linear_combination -(S j).map ι*ez-(S i).map ι*ew
  have dn:=left_ne_zero_of_mul (eq ▸ nn : (z-w)*((S i).map ι*(S j).map ι*t.map ι)≠0)
  have rn:reflect k (z-w)≠0 := fun h=>dn (reflect_eq_zero_iff.mp h)
  have dd := (natDegree_sub_le z w).trans (max_le dz dw)
  have h:l≤ rootMultiplicity 0 (reflect k (z-w)):=by
    apply (le_rootMultiplicity_iff rn).mpr
    rw [C_0,sub_zero,reflect_sub]
    exact dv
  rw [reflection_order _ _ dn dd] at h
  have p:=congrArg natDegree eq
  have si:=mapped (a.base i hi).1
  have sj:=mapped (a.base j hj).1
  have st:=mapped a.tn
  rw [natDegree_mul (mapped cn) pn,natDegree_mul dn (mul_ne_zero (mul_ne_zero si sj) st),
    natDegree_mul (mul_ne_zero si sj) st,natDegree_mul si sj] at p
  simp only [natDegree_map] at p
  unfold width
  omega

theorem infinite47 (ready:InfReady D ix) :
    ∃ (d:Slot47) (v:ℕ),v≤4*ix+HeightSlack47 D ix ∧
      d.d.cost+9*9425^2*v≤9425^2*(R D+20*ix-(resultant47 D).natDegree) ∧
      (∀i∈U,(hval D P S t i).natDegree≤ heightH D S t ix i ∧
        9425*(heightH D S t ix i-(hval D P S t i).natDegree)≤ d.credit i+9425*v ∧
        d.cnt i i≤ heightH D S t ix i-(hval D P S t i).natDegree) ∧
      (∀i∈U,∀j∈U,i≠j→ d.cnt i j≤ width S t ix i j-(dif P S i j).natDegree) := by
  obtain ⟨c,b,cn,der,eq,_⟩:=common47 U (q t S) (fun _ hi=>a.qn hi)
  obtain ⟨height,d,v,cap,fee,earn⟩:=ready c cn
  let z (i:K):=(b i*P i).map ι
  let k:=1048575+ix+c.natDegree
  let w:Slot47:=⟨d,fun _=>True,fun i=>reflect k (z i)⟩
  have bn (i:K) (hi:i∈U) : b i≠0:=right_ne_zero_of_mul
    (show q t S i*b i≠0 from (eq i hi) ▸ cn)
  have bd (i:K) (hi:i∈U) : c.natDegree=(S i).natDegree+t.natDegree+(b i).natDegree:=by
    rw [eq i hi,natDegree_mul (a.qn hi) (bn i hi),q,natDegree_mul (a.base _ hi).1 a.tn]
  have zd (i:K) (hi:i∈U) : (z i).natDegree≤ k:=by
    unfold z k
    rw [natDegree_map,bd i hi]
    have :=a.deg i hi
    exact natDegree_mul_le.trans (by omega)
  refine ⟨w,v,cap,fee,?_,?_⟩
  · intro i hi
    obtain ⟨gr,n,e⟩:=scalar_sect47 cn der (eq i hi) (a.graph i hi)
    have h:=earn (z i) (zd i hi) n gr
    have sc:=height _ (zd i hi)
    have dd:((H47 D c).eval (z i)).natDegree=4*(b i).natDegree+(hval D P S t i).natDegree:=by
      unfold z
      have n₀:=mapped (a.hn hi)
      change (liftH D (P i) (q t S i)).map ι≠0 at n₀
      rw [e,natDegree_mul (pow_ne_zero 4 (mapped (bn i hi))) n₀,natDegree_pow,natDegree_map,natDegree_map]
      rfl
    dsimp only at h
    rw [dd] at h sc
    have be:=bd i hi
    unfold heightH cover
    rw [Slot47.self]
    simp only [w,Slot47.credit,ite_true,k]
    omega
  · intro i hi j hj ne
    apply w.bound
    intro l _ _ dv
    have e (i:K) (hi:i∈U) : z i*(S i*t).map ι=c.map ι*(P i).map ι:=by
      unfold z
      rw [eq i hi]
      simp only [q,Polynomial.map_mul]
      ring
    exact a.inf_pair hi hj ne cn (e i hi) (e j hj) (zd i hi) (zd j hj) l dv

end
end Graph47
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)

section base
variable {F:Type*} [Field F]

theorem tight_weight47 (p:BiPoly F) (w r:ℕ) :
    WeightedCap w r p ↔ wdegBi w p≤ r := by
  rw [B6401KerD2.wdegBi,Finset.sup_le_iff]
  simp only [WeightedCap,Polynomial.mem_support_iff]

theorem attained47 {p:BiPoly F} (pn:p≠0) (w r:ℕ) (eq:wdegBi w p=r) :
    ∃ j,(p.coeff j)≠0 ∧ (p.coeff j).natDegree+j*w=r := by
  subst r
  have ne:p.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp pn)
  obtain ⟨j,hj,e⟩:=Finset.exists_mem_eq_sup p.support ne (fun j=>(p.coeff j).natDegree+j*w)
  exact ⟨j,Polynomial.mem_support_iff.mp hj,e.symm⟩

theorem primitive_weight47 {p:BiPoly F} (w r:ℕ)
    (cap:WeightedCap w r p) (pr:residue (infinityChart w r p)≠0) :
    ∃ j,(p.coeff j)≠0 ∧ (p.coeff j).natDegree+j*w=r := by
  by_contra! h
  apply pr
  ext j
  rw [residue,coeff_map,infinity_coeff,coeff_zero]
  change (reflect (r-j*w) (p.coeff j)).eval 0=0
  by_cases z:p.coeff j=0
  · rw [z,reflect_eq_zero_iff.mpr rfl,eval_zero]
  have low: (p.coeff j).natDegree< r-j*w := by
    have := cap j z
    have := h j z
    omega

  rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0≤ r-j*w), Nat.sub_zero]
  exact coeff_eq_zero_of_natDegree_lt low
end base

end
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)

section large
variable {p:BiPoly K} {d:ℕ} (u:K[X]) (hp:p.natDegree≤ d)

include hp

theorem large_coeff47 (j:ℕ) :
    (large47 p u d).coeff j=(p.map (mapRingHom ι)).coeff j * (u.map ι)^(d-j) := by
  rw [large47, coeff_map,scale_coeff47 _ hp j,coeff_map,map_mul,map_pow]
  rfl

theorem large_weight47 (ix:ℕ) {w r:ℕ} (cap:WeightedCap w r (p.map (mapRingHom ι))) :
    WeightedCap (w+ix+u.natDegree) (r+d*(ix+u.natDegree)) (large47 p u d) := by
  intro j jn
  rw [large_coeff47 u hp] at jn ⊢
  have n:=left_ne_zero_of_mul jn
  have jle:j≤ d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
  have a:=cap j n
  rw [natDegree_mul n (right_ne_zero_of_mul jn),natDegree_pow,natDegree_map]
  have z:=Nat.mul_le_mul_right ix jle
  have y:=Nat.mul_le_mul_right u.natDegree jle
  rw [mul_add,mul_add,mul_add,Nat.sub_mul]
  omega

theorem large_lower47 (un:u≠0) (ix w j:ℕ) (n:(p.map (mapRingHom ι)).coeff j≠0) :
    ((p.map (mapRingHom ι)).coeff j).natDegree+j*w+j*ix+d*u.natDegree≤
    wdegBi (w+ix+u.natDegree) (large47 p u d) := by
  have jle:j≤ d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
  have y:=Nat.mul_le_mul_right u.natDegree jle

  have vn:(u.map ι)^(d-j)≠0:=pow_ne_zero _ (map_ne_zero un)
  have t:=((tight_weight47 (large47 p u d) (w+ix+u.natDegree) _).mpr le_rfl) j
  rw [large_coeff47 u hp] at t
  specialize t (mul_ne_zero n vn)
  rw [natDegree_mul n vn,natDegree_pow,natDegree_map,mul_add,mul_add,Nat.sub_mul] at t
  omega
end large


end
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)

theorem weighted_height47 (ct:ChartNative47 D) (u:K[X]) (_un:u≠0) (ix:ℕ) (_small:ix≤9000) :
    ∀P:L[X],P.natDegree≤1048575+ix+u.natDegree→
    ((H47 D u).eval P).natDegree≤ H D+4*(ix+u.natDegree) := by
  intro P pd
  exact eval_degree_le_of_cap _ _ _ _ pd (large_weight47 u D.f1_natDegree_eq.le ix ct.hw)

theorem weighted_slack47 (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix:ℕ) (small:ix≤9000)
    (v:ℕ)
    (wf:v+wdegBi (1048575+ix+u.natDegree) (F47 D u)≤ D.W_F+5*(ix+u.natDegree))
    (wh:v+wdegBi (1048575+ix+u.natDegree) (H47 D u)≤ H D+4*(ix+u.natDegree)) :
    v≤4*ix+HeightSlack47 D ix := by
  have v5:v≤5*ix:=by
    rcases ct.inf with t|t
    · obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.fw t
      have lw:=large_lower47 u D.f0_natDegree_le un ix 1048575 j jn
      unfold F47 at wf
      unfold f at eq
      omega
    · obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.hw t
      have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 j jn
      unfold H47 at wh
      unfold h at eq
      omega

  have gl : ∀j:Fin 3,D.gj j ≠ 0 →
      v+(D.gj j).natDegree+2*j.val*(1048575+ix)≤ H D+4*ix := by
    intro j n
    have eq:(h D).coeff (2*j.val)=(D.gj j).map ι:= by
      rw [h,coeff_map,D.f1_coeff_even]
      rfl
    have m:(h D).coeff (2*j.val)≠0:=eq.symm ▸ (map_ne_zero n (f:=ι))
    have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 (2*j.val) m
    unfold h at eq
    rw [eq,natDegree_map] at lw
    unfold H47 at wh
    rw [mul_add]
    omega
  have hWF:=D.hWF_lo
  change 5242875≤ D.W_F+1 at hWF
  suffices v-4*ix≤ HeightSlack47 D ix by omega
  apply le_min (by omega)
  apply le_min
  · have two:=gl 2 D.g2_ne_zero
    change v+(D.gj 2).natDegree+4*(1048575+ix)≤ D.W_F-1048574+4*ix at two
    omega
  by_cases n:D.gj 1=0
  · rw [n,natDegree_zero]
    omega
  have one:=gl 1 n
  change v+(D.gj 1).natDegree+2*(1048575+ix)≤ D.W_F-1048574+4*ix at one
  omega

end
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)

theorem weighted_chart47 (w W H D : ℕ) (f h:BiPoly L)
    (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
    (fc:f.natDegree≤5) (hc:h.natDegree=4)
    (fw:WeightedCap w W f) (hw:WeightedCap w H h)
    (rn:resultant f h 5 4≠0) :
    ∃ (d:Deck L) (v:ℕ),v+wdegBi w f≤ W ∧ v+wdegBi w h≤ H ∧
      d.cost+9*9425^2*v≤9425^2*(D-(resultant f h 5 4).natDegree) ∧
      ∀P:L[X],P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        9425*(H-(h.eval P).natDegree)≤ d.reward (reflect w P)+9425*v ∧
        d.count (reflect w P)≤ H-(h.eval P).natDegree := by
  let v:=min (W-wdegBi w f) (H-wdegBi w h)
  have wf:=(tight_weight47 f w W).mp fw
  have wh:=(tight_weight47 h w H).mp hw
  have vf:v+wdegBi w f≤ W:=by unfold v;omega
  have vh:v+wdegBi w h≤ H:=by unfold v;omega
  have nf:WeightedCap w (W-v) f:=(tight_weight47 f _ _).mpr (by omega)
  have nh:WeightedCap w (H-v) h:=(tight_weight47 h _ _).mpr (by omega)
  have pr:residue (infinityChart w (W-v) f)≠0 ∨ residue (infinityChart w (H-v) h)≠0:=by

    rcases le_total (W-wdegBi w f) (H-wdegBi w h) with t|t
    · have n:f≠0:=by intro e;apply rn;rw [e,resultant_zero_left];simp
      exact Or.inl (infinity_cap_primitive _ _ _ (attained47 n _ _ (by unfold v;omega)))
    · have n:h≠0:=by intro e;apply rn;rw [e,resultant_zero_right];simp
      exact Or.inr (infinity_cap_primitive _ _ _ (attained47 n _ _ (by unfold v;omega)))
  have top:=nh h.natDegree (by
    rw [coeff_natDegree, ne_eq,leadingCoeff_eq_zero]
    intro e
    simp [e] at hc)
  rw [hc] at top
  have bal:(W-v)*4+(H-v)*5=D-9*v+w*(5*4):=by omega
  have rd:=(natDegree_resultant_le_wdegBi w (W-v) (H-v) 5 4 f h
    ((tight_weight47 f _ _).mp nf) ((tight_weight47 h _ _).mp nh) fc hc.le)
  obtain ⟨d,c,r⟩:=infinity_deck47 H w (W-v) (H-v) (D-9*v) f h wpos (by omega)
    bal fc hc.le nf nh rn (by omega) pr
  refine ⟨d,v,vf,vh,by omega,?_⟩
  intro P pd hn eq
  have lim:=eval_degree_le_of_cap _ _ h P pd nh
  obtain ⟨x,y⟩:=r P pd hn eq (by omega)
  constructor <;> omega

end
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)
theorem weighted_scale47 (u:K[X]) (D:KerD45Data) :
    resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*resultant47 D := by
  have m:=S47.scaled D u 0
  rw [taylor_zero,taylor_zero] at m
  unfold F47 H47 large47
  rw [resultant_map_map,m]
  unfold resultant47 f h
  rw [resultant_map_map,map_mul,map_pow]
  rfl

theorem weighted_upper47 (u:K[X]) (D:KerD45Data) :
    (F47 D u).natDegree≤5 ∧ (H47 D u).natDegree=4 := by
  constructor
  · apply natDegree_map_le.trans
    unfold S47.sc
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_scaleRoots]
    exact D.f0_natDegree_le
  · unfold H47 large47
    rw [S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
      natDegree_scaleRoots,D.f1_natDegree_eq]


theorem weighted_inf47 (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix:ℕ) (small:ix≤9000)
    (_ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (_hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F) :
    ∃ (d:Deck L) (v:ℕ),v≤4*ix+HeightSlack47 D ix ∧
    d.cost+9*9425^2*v≤9425^2*(R D+20*ix-(resultant47 D).natDegree) ∧
    ∀P:L[X],P.natDegree≤1048575+ix+u.natDegree→(H47 D u).eval P≠0→
    (F47 D u).eval P=(H47 D u).eval P*P.derivative→
    let m:=H D+4*(ix+u.natDegree)-((H47 D u).eval P).natDegree
    9425*m≤ d.reward (reflect (1048575+ix+u.natDegree) P)+9425*v ∧
    d.count (reflect (1048575+ix+u.natDegree) P)≤ m := by

  have low:5242875≤ D.W_F+1:=D.hWF_lo
  obtain ⟨fc,hc⟩:=weighted_upper47 u D
  have up:(u.map ι)^20≠0:=pow_ne_zero _ (map_ne_zero un)
  have rn:resultant (F47 D u) (H47 D u) 5 4≠0:=by
    rw [weighted_scale47]
    exact mul_ne_zero up ct.rn
  obtain ⟨d,v,vf,vh,b,earn⟩:=weighted_chart47 (1048575+ix+u.natDegree)
    (D.W_F+5*(ix+u.natDegree)) (H D+4*(ix+u.natDegree))
    (R D+20*(ix+u.natDegree)) _ _ (by omega) (by unfold N47.H;omega)
    (by unfold N47.R N47.H;omega) fc hc
    (large_weight47 u D.f0_natDegree_le ix ct.fw)
    (large_weight47 u D.f1_natDegree_eq.le ix ct.hw) rn
  refine ⟨d,v,weighted_slack47 ct u un ix small v vf vh,?_,earn⟩
  rw [weighted_scale47,natDegree_mul up (show resultant47 D≠0 from ct.rn),
    natDegree_pow,natDegree_map] at b
  omega

end
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

def stones (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]):Finset K[X] :=
  insert r (insert t (insert u (insert g (insert D.ResY (U.image (hval D P S t))))))

def site (pool0:Finset K[X]) : Finset L :=
  (Finset.univ.image x) ∪ pool0.biUnion (fun p=>(p.map ι).roots.toFinset)
def away (M:Finset L) := M \ (Finset.univ.image x)
def places (M:Finset L) : Finset (Option L) := insert none (M.image some)

theorem split_fin (M:Finset L) (sub:Finset.univ.image x⊆M) (f:L→ℕ) :
    (∑v∈M,f v)=(∑i,f (x i))+(∑v∈away M,f v) := by
  rw [←Finset.sum_image x_inj.injOn,away,add_comm,Finset.sum_sdiff sub]

theorem split_inf (M:Finset L) (f:Option L→ℕ) :
    (∑v∈places M,f v)=f none+(∑v∈M,f (some v)) := by
  rw [places,Finset.sum_insert (by simp),Finset.sum_image (show Function.Injective (some:L→ Option L) from
    fun _ _ h=>Option.some.inj h).injOn]

theorem sum_roots (B:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆B) :
    (∑z∈B,rootMultiplicity z p)=p.natDegree := by
  simp_rw [←count_roots]
  rw [←Finset.sum_subset inc]
  · rw [Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
  · intro z _ hz
    exact Multiset.count_eq_zero.mpr (fun hm=>hz (Multiset.mem_toFinset.mpr hm))

theorem upto (B:Finset L) (p:L[X]) :
    (∑z∈B,rootMultiplicity z p)≤ p.natDegree := by
  let V:=B∪p.roots.toFinset
  rw [←sum_roots V p Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

theorem upto_ord (B:Finset L) (p:K[X]) :
    (∑z∈B,ord z p)≤ p.natDegree := (upto B _).trans_eq (natDegree_map ι)

theorem whole (pool0:Finset K[X]) {p:K[X]} (hp:p∈pool0) :
    (∑z∈site pool0,ord z p)=p.natDegree := by
  have inc : (p.map ι).roots.toFinset⊆site pool0 :=
    fun z hz=>Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩))
  exact (sum_roots _ _ inc).trans (natDegree_map _)

structure Ground (M:Finset L) (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]) : Prop where
  grid : Finset.univ.image x⊆M
  cash : (D.ResY.map ι).roots.toFinset⊆M
  dr : (∑v∈M,ord v r)=r.natDegree
  spend : (∑v∈M,fee r t u g v)=20*r.natDegree+9*u.natDegree+12*t.natDegree+13*g.natDegree
  debit : (∑v∈M,take r t u g v)=4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree
  hdeg : ∀j∈U,(∑v∈M,ord v (hval D P S t j))=(hval D P S t j).natDegree

theorem ground : ∃M:Finset L,Ground M U D P S r t u g := by
  let V:=stones U D P S r t u g
  have a0:=whole V (show r∈V by simp [V,stones])
  have b0:=whole V (show t∈V by simp [V,stones])
  have c0:=whole V (show u∈V by simp [V,stones])
  have d0:=whole V (show g∈V by simp [V,stones])
  refine ⟨site V,Finset.subset_union_left,?_,a0,?_,?_,?_⟩
  · intro j hj
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨D.ResY,by simp [V,stones],hj⟩))
  · simp only [fee,Finset.sum_add_distrib,←Finset.mul_sum,a0,b0,c0,d0]
  · simp only [take,Finset.sum_add_distrib,←Finset.mul_sum,a0,b0,c0,d0]
  intro j hj
  apply whole
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))))

theorem infReady47 (ct:ChartNative47 D) (sm:ix≤9000)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F) : InfReady D ix :=
  fun c cn=>⟨weighted_height47 ct c cn ix sm, weighted_inf47 ct c cn ix sm ha hb⟩

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

structure Ledger (U:Finset K) (D:KerD45Data) (P S:K→ K[X]) (r t u g:K[X]) (ix:ℕ) where
  d:Option L→ Slot47
  c:I→ℕ
  l:ℕ
  lc:l≤4*ix+HeightSlack47 D ix
  inf:(d none).d.cost+9*9425^2*l≤9425^2*(R D+20*ix-(resultant47 D).natDegree)
  ina:∀i∈U,(hval D P S t i).natDegree≤ heightH D S t ix i ∧
        9425*(heightH D S t ix i-(hval D P S t i).natDegree)≤(d none).credit i+9425*l ∧
        (d none).cnt i i≤ heightH D S t ix i-(hval D P S t i).natDegree
  inp:∀i∈U,∀j∈U,i≠j→(d none).cnt i j≤ width S t ix i j-(dif P S i j).natDegree
  spend:∀i,(d (some (x i))).d.cost+gain49 D r t u (x i)+9425^2*fee r t u g (x i)+3104700318*zero D i+1214000000*one D i+2783000000*pilot D t i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c i
  mark:∀i,i∈regular D → [y D i]∈(d (some (x i))).d.keys ∧ ∀j∈U,
      (70531:ℤ)^2 ≤ (d (some (x i))).value j [y D i]*(d (some (x i))).value j [y D i]+4106200000*(getFit D P S t j i:ℤ)
  earn:∀i,∀j∈U,9425*ord (x i) (hval D P S t j)+42256*getFit D P S t j i+10619*three D i+c i ≤
       (d (some (x i))).credit j+9425*take r t u g (x i) ∧
       (d (some (x i))).cnt j j+2*getFit D P S t j i ≤ ord (x i) (hval D P S t j)+4*(zero D i+one D i)
  atp:∀i,∀j∈U,∀k∈U,j≠k→(d (some (x i))).cnt j k+ord (x i) r≤ ord (x i) (dif P S j k)
  out:∀v∉Finset.univ.image x,(d (some v)).d.cost+gain49 D r t u v+9425^2*fee r t u g v≤9425^2*rootMultiplicity v (resultant47 D) ∧
      (∀i∈U,9425*ord v (hval D P S t i)≤(d (some v)).credit i+9425*take r t u g v ∧
        (d (some v)).cnt i i≤ ord v (hval D P S t i)) ∧
      (∀i∈U,∀j∈U,i≠j→(d (some v)).cnt i j+ord v r≤ ord v (dif P S i j))

private theorem assemble {α β γ:Type} [Fintype α] (x:α→β) (x_inj:Function.Injective x) (de:γ) (q0:α→γ) (q1:β→γ) :
    ∃d:Option β→γ,d none=de ∧ (∀i,d (some (x i))=q0 i) ∧ (∀v∉Finset.univ.image x,d (some v)=q1 v) := by
  let onF (v:β):γ:=if h:∃i,x i=v then q0 h.choose else q1 v
  have onX (i:α) : onF (x i)=q0 i:=by
    simp only [onF,dite_eq_left (show ∃j,x j=x i from ⟨i,rfl⟩)]
    exact congrArg q0 (x_inj (Exists.choose_spec (show ∃j,x j=x i from ⟨i,rfl⟩)))
  let d:Option β→γ:=fun v=>Option.elim v de onF
  refine ⟨d,rfl,onX,?_⟩
  intro v hv
  have hh:¬∃i,x i=v:=by simpa using hv
  simp only [d,Option.elim,onF,dite_eq_right hh]

include a

theorem ledger (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ready:InfReady D ix) :
    Nonempty (Ledger U D P S r t u g ix) := by
  obtain ⟨de,l,lc,inf,ina,inp⟩:=a.infinite47 ready
  choose q0 c sp mk er ap using fun i=>a.finite_grid47 ct i (cap i)
  choose q1 out using fun v=>a.finite_out47 ct v
  obtain ⟨d,hd,hx,hy⟩:=assemble x x_inj de q0 q1
  refine ⟨d,c,l,lc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hd]; exact inf
  · rw [hd]; exact ina
  · rw [hd]; exact inp
  · intro i;rw [hx];exact sp i
  · intro i;rw [hx];exact mk i
  · intro i;rw [hx];exact er i
  · intro i;rw [hx];exact ap i
  · intro v hv;rw [hy v hv];exact out v

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L} 

namespace Ledger
variable (b:Ledger U D P S r t u g ix) (w:Ground M U D P S r t u g)

def funds (M:Finset L) := ∑v∈places M,(b.d v).d.cost
def reward (M:Finset L) (i:K) := ∑v∈places M,(b.d v).credit i
def tally (M:Finset L) (i j:K) := ∑v∈places M,(b.d v).cnt i j
def charge := ∑i,b.c i
def good (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K):=(fitsProjective47 D (P j) (S j*t) t).card

theorem fits_sum (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) :
    (∑i,getFit D P S t j i)=good D P S t j := by
  simp only [getFit,flag_sum,good,Finset.filter_mem_eq_inter,Finset.univ_inter]

include w

theorem left49 (ct:ChartNative47 D) :
    b.funds M+17766125*back49 D r t u+9425^2*(20*r.natDegree+9*u.natDegree+12*t.natDegree+13*g.natDegree+9*b.l)+
      3104700318*D.n0+1214000000*D.n1+2783000000*Tloss47 D t ≤
    9425^2*(R D+20*ix)+3997485086*2097152+3426426789*D.n3+200000*b.charge := by
  have grid:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.spend i
  have far0:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).1
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,pilot_sum,Finset.sum_const,
    Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at grid far0
  have ub:=upto M (resultant47 D)
  have pay:=w.spend
  have deg:(resultant47 D).natDegree≤ R D:=ct.rd
  have inf:=b.inf
  rw [funds,charge,split_inf,split_fin M w.grid]
  have cash:17766125*back49 D r t u≤∑v∈M,gain49 D r t u v:=by
    simp only [gain49,←Finset.mul_sum]
    apply Nat.mul_le_mul_left
    unfold back49
    have rr:rebate49 D r (t^2*u)≤∑v∈M,refund49 D r (t^2*u) v:=
      Finset.sum_le_sum_of_subset w.cash
    have le (a b:ℕ):a≤ a-b+b:=by omega
    have de:=Finset.sum_le_sum (s:=M) fun v _=>le
      (refund49 D r (t^2*u) v) (ord v u+9*ord v t)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at de
    have ut:=upto_ord M u
    have tt:=upto_ord M t
    omega
  rw [split_fin M w.grid] at ub pay cash
  omega

theorem left (ct:ChartNative47 D) :
    b.funds M+9425^2*(20*r.natDegree+9*u.natDegree+12*t.natDegree+13*g.natDegree+9*b.l)+
      3104700318*D.n0+1214000000*D.n1+2783000000*Tloss47 D t ≤
    9425^2*(R D+20*ix)+3997485086*2097152+3426426789*D.n3+200000*b.charge := by
  have :=b.left49 w ct
  omega

theorem right (j:K) (hj:j∈U) :
    9425*heightH D S t ix j+42256*good D P S t j+10619*D.n3+b.charge ≤
      b.reward M j+9425*(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree+b.l) ∧
    b.tally M j j+2*good D P S t j ≤ heightH D S t ix j+4*(D.n0+D.n1) := by
  have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).1
  have g2:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).2
  have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).1
  have f2:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).2
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,fits_sum] at g1 g2 f1
  have pay:=w.debit
  have ub:=w.hdeg j hj
  obtain ⟨hl,inf,bnd⟩:=b.ina j hj
  rw [split_fin M w.grid] at ub pay
  constructor
  · rw [charge,reward,split_inf,split_fin M w.grid]
    omega
  · rw [tally,split_inf,split_fin M w.grid]
    omega

include a
theorem pair (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
    b.tally M j k+r.natDegree ≤ width S t ix j k := by
  have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.atp i j hj k hk ne
  have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).2.2 j hj k hk ne
  simp only [Finset.sum_add_distrib] at g1 f1
  have pay:=w.dr
  have ub:=upto_ord M (dif P S j k)
  have inf:=b.inp j hj k hk ne
  have deg:=a.dd hj hk
  rw [split_fin M w.grid] at ub pay
  rw [tally,split_inf,split_fin M w.grid]
  omega

end Ledger

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L} 

namespace Ledger
variable (b:Ledger U D P S r t u g ix) (w:Ground M U D P S r t u g)


def sites (M:Finset L) := active (places M) fun v=>(b.d v).d
def row (j:K) (k:Coord L) := (b.d k.1).value j k.2
def bad (D:KerD45Data) := D.n0+D.n1+D.n3

theorem bad_cap (ar:Area D) : bad D≤15000 := by
  obtain ⟨l,h,e,_⟩:=ar
  rw [bad]
  omega

theorem gs (M:Finset L) (i j:K) :
    gram (b.sites M) b.row i j = (b.funds M:ℤ)+10000000000*(b.tally M i j:ℤ)-
      100000*((b.reward M i:ℤ)+(b.reward M j:ℤ)) := by
  unfold gram sites active row funds tally reward
  rw [Finset.sum_sigma]
  push_cast
  simp only [Slot47.trace,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

include w
theorem sub : targets D⊆b.sites M := by
  intro k hk
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
  have hm:x i∈M:=w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have ss:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
  exact Finset.mem_sigma.mpr ⟨ss,(b.mark i hi).1⟩

omit w in
theorem diag (j:K) (hj:j∈U) (lim:good D P S t j≤1480000) :
    4355000000000000-5000000000*(bad D:ℤ) ≤ gram (targets D) b.row j j := by
  have sz:=sumsR D
  have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2 j hj
  have hits : (∑i∈regular D,getFit D P S t j i) ≤ good D P S t j := by
    rw [←fits_sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hits' : (∑i∈regular D,(getFit D P S t j i:ℤ))≤1480000 := by
    exact_mod_cast hits.trans lim
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at g
  unfold gram targets
  rw [Finset.sum_image (target_inj D).injOn,bad]
  change _≤∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
  omega

end Ledger

end
end Graph47
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L} 

namespace Ledger
variable (b:Ledger U D P S r t u g ix) (w:Ground M U D P S r t u g)


def rate (D:KerD45Data) (t:K[X]) (db dt du ix loss:ℕ) (s:ℤ) : Prop :=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+9665000000*(dt:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ) ≤ s*10000000000+2783000000*(Tloss47 D t:ℤ)

def bill (M:Finset L) (j:K):ℤ :=
  (b.funds M:ℤ)+10000000000*((width S t ix j j:ℤ)-(r.natDegree:ℤ))-200000*(b.reward M j:ℤ)

variable {s:ℤ} (ct:ChartNative47 D) (ok:rate D t r.natDegree t.natDegree u.natDegree ix loss s)
include a w ct ok
theorem fee_bound (j:K) (hj:j∈U) :
    b.bill M j+8451200000*((good D P S t j:ℤ)+(loss:ℤ)-1479141) ≤
      s*10000000000-7000000*(bad D:ℤ) := by
  have sp:=b.left w ct
  have er:=(b.right w j hj).1
  have sz:=D.hWF_lo
  norm_num [wY] at sz
  unfold R N47.H at sp
  unfold heightH cover N47.H at er
  have lc:=b.lc
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have sd:=(a.base j hj).2.1
  unfold rate at ok
  unfold bill bad width
  omega

theorem side (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
    gram (b.sites M) b.row j k ≤ s*10000000000-7000000*(bad D:ℤ) ∧
    (s≤516 → 1480000< good D P S t j → 1480000< good D P S t k →
      gram (b.sites M) b.row j k ≤ -1000000000000) := by
  have jp:=b.fee_bound a w ct ok j hj
  have kp:=b.fee_bound a w ct ok k hk
  have js:1479141≤ good D P S t j+loss:=a.many j hj
  have ks:1479141≤ good D P S t k+loss:=a.many k hk
  have pair:=b.pair a w j hj k hk ne
  unfold bill width at jp kp
  unfold width at pair
  rw [gs]
  omega

theorem top (ar:Area D) (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (sl:s≤516) (j:K) (hj:j∈U) :
    gram (b.sites M) b.row j j≤7250000000000000 ∧
    (bad D≤24000 → gram (b.sites M) b.row j j≤6100000000000000) := by
  have jp:=b.fee_bound a w ct ok j hj
  have js:1479141≤ good D P S t j+loss:=a.many j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  obtain ⟨low,high,exc,cap,_,dense⟩:=ar
  unfold bill width at jp
  unfold heightH cover at er
  rw [gs]
  rw [bad] at jp ⊢
  omega

end Ledger

end
end Graph47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
