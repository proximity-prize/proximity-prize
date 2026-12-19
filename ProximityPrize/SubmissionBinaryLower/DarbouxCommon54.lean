import ProximityPrize.SubmissionBinaryLower.BlockDarbouxResidual51
set_option Elab.async false
set_option maxHeartbeats 920000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable [Fintype I] (P Q:I→ L[X]) (M:I→ℕ)
theorem coverShared54 {m:ℕ} (mm:∀i,3*m≤M i)
  (det:∀i j,X^m∣P i*Q j-Q i*P j) (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  : Cover (kernel P Q M) (fun _=>(↑(3*m:ℕ):ℝ)) (9*(m:ℝ)):=by
 intro c
 let b:=m+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw [←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw [decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw [Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈Finset.range m,f n)≤∑n∈Finset.range b,f n:=by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by unfold b;omega)) ?_
  intro n _ _
  exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq) _ (fun _ _ _ _=>Finset.mem_univ _)
 have eqm (n:ℕ) (hn:n∈Finset.range m):f n=(∑i,c i)^2:=by
  have hn':=Finset.mem_range.mp hn
  have all (i j:I):tie P Q M n i j:=by
   have:=mm i
   have:=mm j
   exact ⟨by omega,by omega,(pow_dvd_pow X hn').trans (det i j)⟩
  simp only [f,fee,row,all,↓reduceIte,←Finset.sum_mul,sq]
 rw [Finset.sum_congr rfl eqm,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
 rw [←Finset.sum_mul]
 push_cast
 unfold f fee at h
 linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg ((∑i,c i)+3))]
end
open FifthJet
local notation "FracL" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] FracL
local notation "V("y")" => eval₂RingHom ψ y
structure Shared54 (r:L[X]) (h:BiPoly L) (P Q:I→ L[X]):Prop where
 cop:∀i,IsCoprime r (Q i)
 det:∀i j,r∣P i*Q j-Q i*P j
 val:∀i,r∣form h 4 (P i) (Q i)
variable {w G J e:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]} {r:L[X]}
variable {σ:Hasse (FractionRing L[X])} (N:Native (F:=L) σ)
def order54 (r:L[X]):Option L→ℕ
 | none=>0
 | some x=>r.rootMultiplicity x
def earn54 (r:L[X]) (k:Option L→I→ℕ) (x:Option L) (i:I):=k x i+3*order54 r x
def fee54 (r:L[X]) (f:Option L→ℝ) (x:Option L):=f x+9*(order54 r x:ℝ)
namespace Sheet
variable (z:Sheet w G J 1 e g B P Q)
include z in
theorem sharedFix54 {x:L} (pos:0<r.rootMultiplicity x) (sd:Shared54 r h P Q)
  (nl:Native (F:=L) σ) (hd:h.natDegree≤4) (room:2*1+14≤e)
  (eq:∀i,let y:=ψ (P i)/ψ (Q i)
    V(y) B=(V(y) g)^2*(V(y) h)^3*σ.d2 y):
  fixes w G J 1 e g B P Q (fun _ _=>3*r.rootMultiplicity x) (some x):=by
  let m:=r.rootMultiplicity x
  let p:=fun i=>taylor x (P i)
  let q:=fun i=>taylor x (Q i)
  have gh:(g.map (shifted x)).natDegree≤1:=natDegree_map_le.trans z.gd
  have bh:(B.map (shifted x)).natDegree≤e:=natDegree_map_le.trans z.bd
  have hh:(h.map (shifted x)).natDegree≤4:=natDegree_map_le.trans hd
  have dv:X^m∣taylor x r:=(taylor_power_dvd _ _ _).mpr (pow_rootMultiplicity_dvd _ _)
  have rz:r.eval x=0:=by
   by_contra bad
   rw [rootMultiplicity_eq_zero bad] at pos
   omega
  intro i
  refine ⟨B.map (shifted x),bh,by simp [chart],fun _=>rfl,?_⟩
  intro j _
  let y:=ψ (P j)/ψ (Q j)
  let u:=Grove.move x y
  have nz:ψ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] FracL)).mpr (z.qn j)
  have ye:ψ (Q j)*y=ψ (P j):=mul_div_cancel₀ _ nz
  have zy:ψ (q j)*u=ψ (p j):=by
   dsimp only [p,q,u]
   rw [←move_map,←move_map,←map_mul,ye]
  have qr:(q j).eval 0≠0:=by
   simp only [q,taylor_eval,zero_add,add_zero]
   obtain ⟨A,C,hc⟩:=sd.cop j
   intro n
   have ce:=congrArg (eval x) hc
   simp [eval_add,eval_mul,rz,n] at ce
  have qn:q j≠0:=fun ht=>qr (by rw [ht,eval_zero])
  have uh:high 0 u:=divreg qr (by rw [zy];exact high.basic _)
  have val:high m (V(u) (h.map (shifted x))):=by
   have dd:X^m∣form (h.map (shifted x)) 4 (p j) (q j):=by
    rw [←show (shifted x) (form h 4 (P j) (Q j))=form (h.map (shifted x)) 4 (p j) (q j)
     from form_map (shifted x) _ _ _ _]
    exact dv.trans (map_dvd (shifted x) (sd.val j))
   have d:=hpoly dd
   rw [frmRat _ 4 hh qn zy,←map_pow] at d
   exact divreg (by rw [eval_pow];exact pow_ne_zero _ qr) d
  have zr:V(u) (B.map (shifted x))=V(u) (g.map (shifted x))^2*
   (V(u) (h.map (shifted x))^3*σ.d2 u):=by
   have e:=congrArg (Grove.move x) (eq j)
   rw [map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(move_d12 nl x _).2,mul_assoc] at e
   exact e
  let a:=valueG w G 1 g P Q (some x) j
  have ag:X^a∣form (g.map (shifted x)) 1 (p j) (q j):=by
   change X^((form (g.map (shifted x)) 1 (p j) (q j)).rootMultiplicity 0)∣_
   simpa only [sub_zero,map_zero] using pow_rootMultiplicity_dvd (form (g.map (shifted x)) 1 (p j) (q j)) 0
  have jet:=high.mul (high.pow val 3) (regular12 nl uh).2
  have r₀:=chargeBound (A:=0) (k:=3*m) gh bh room (by simp) qn zy zr ag
    (by rw [map_zero,add_zero,Nat.mul_comm 3 m];exact jet)
  rw [mul_zero,add_zero] at r₀
  exact r₀
variable [Fintype I]
include z in
theorem lift8At54 [IsAlgClosed L] (ee:e=16∨e=17)
  (α:L→L) (c:L→ℕ) (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤centerCap52 e)
  (fix:∀x,fixes w G J 1 e g B P Q (wage P Q α c) x):
  ∀x,2*s*(∑i,(4*(valueG w G 1 g P Q x i:ℝ)+wage P Q α (lift8 c) x i))≤
    8*((resultant (chart w G g x) (chart w J B x) 1 e).rootMultiplicity 0:ℝ)+tariff8 c x+
     s^2*(∑i,∑j,depth w G 1 g P Q (wage P Q α (lift8 c)) x i j):=by
 intro x
 have cov:=z.cover_all α (lift8 c) x
 by_cases no:∀l,x=some l→c l≠4
 ·have eq:wage P Q α (lift8 c) x=wage P Q α c x:=by
   cases x with
   | none=>rfl
   | some l=>funext i;simp only [wage,lift8,no l rfl,↓reduceIte]
  have cost:tariff8 c x=wageCost (lift8 c) x:=by
   cases x with
   | none=>rfl
   | some l=>simp only [tariff8,wageCost,lift8,no l rfl,↓reduceIte]
  rw [cost]
  let m:=wage P Q α (lift8 c)
  have corr:fixes w G J 1 e g B P Q m x:=by
   unfold m fixes
   rw [eq]
   exact fix x
  exact (z.inputs x corr).bill cov s
 push Not at no
 obtain ⟨l,rfl,low⟩:=no
 let k:=wage P Q α c (some l)
 let k':=wage P Q α (lift8 c) (some l)
 let M:=capM w G 1 g P Q (wage P Q α (lift8 c)) (some l)
 have le (i:I):k i≤k' i:=by
  simp only [k,k',wage,lift8,low,↓reduceIte]
  split<;>decide
 have v:=z.inputs _ (fix (some l))
 have r:Inputs (chart w G g (some l)) (chart w J B (some l)) 1 e
   (up w P Q (some l)) (dn Q (some l)) (valueG w G 1 g P Q (some l)) k M:=
  {v with cap:=fun i=>Nat.add_le_add_left (le i) _}
 have real_eq (i:I):(k' i:ℝ)=(5/2)*(k i:ℝ):=by
  simp only [k,k',wage,lift8,low,↓reduceIte]
  split<;>norm_num
 have same:(fun i=>(5/2)*(k i:ℝ))=fun i=>(k' i:ℝ):=funext fun i=>(real_eq i).symm
 have cover:Cover (kernel (up w P Q (some l)) (dn Q (some l)) M) (fun i=>(5/2)*(k i:ℝ)) 100:=by
  rw [same,show (100:ℝ)=wageCost (lift8 c) (some l) by norm_num [wageCost,lift8,low]]
  exact cov
 have cap (i:I):k i≤4:=by simp only [k,wage,low];split<;>decide
 have gain:=r.fourBill51 ee cover cap (oneLayer51 (fun i=>(le i).trans (Nat.le_add_left _ _))
   (x:=α l) (by intro i;simp only [up,dn,k,wage,low,uni,taylor_eval,zero_add])) s sn small
 rw [show tariff8 c (some l)=148 by simp [tariff8,low]]
 simp_rw [←real_eq] at gain
 exact gain
include z in
theorem earn54Bill [IsAlgClosed L] (ee:e=16∨e=17) (V:Finset L)
  (inc:∀i,(form g 1 (P i) (Q i)).roots.toFinset⊆V)
  (α:L→L) (c:L→ℕ) (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤centerCap52 e)
  (fix:∀x,fixes w G J 1 e g B P Q (wage P Q α c) x)
  (sd:Shared54 r h P Q)
  (nl:Native (F:=L) σ) (hd:h.natDegree≤4)
  (eq:∀i,let y:=ψ (P i)/ψ (Q i)
    V(y) B=(V(y) g)^2*(V(y) h)^3*σ.d2 y)
  (free:∀x,r.eval x=0→c x=0):
  let k:=earn54 r (wage P Q α (lift8 c))
  2*s*(4*massV G 1 Q+massK V k)≤
    8*((↑(e:ℕ):ℝ)*G+↑(1:ℕ)*(J:ℝ)-↑(1:ℕ)*↑(e:ℕ)*(w:ℝ))+(∑x∈places V,fee54 r (tariff8 c) x)+
     s^2*(2*massV G 1 Q+massK V k+areaD w Q):=by
 intro k
 apply z.combine V inc k (fee54 r (tariff8 c)) s
 intro x _
 by_cases zero:order54 r x=0
 ·have a:=z.lift8At54 ee α c s sn small fix x
  have tm:capM w G 1 g P Q k x=capM w G 1 g P Q (wage P Q α (lift8 c)) x:=by
   funext i
   simp only [k,capM,earn54,zero,mul_zero,add_zero]
  simp only [depth,tm] at a ⊢
  simpa only [k,fee54,earn54,zero,mul_zero,add_zero,Nat.cast_zero] using a
 cases x with
 | none=>exact (zero rfl).elim
 | some x=>
  change r.rootMultiplicity x≠0 at zero
  have rz:r.eval x=0:=by
   by_contra n
   exact zero (rootMultiplicity_eq_zero n)
  have eq₀:k (some x)=fun _=>3*r.rootMultiplicity x:=by
   funext i
   simp [k,earn54,order54,wage,lift8,free x rz]
  let M:=capM w G 1 g P Q k (some x)
  have co:covers w G 1 g P Q k (some x) (fee54 r (tariff8 c) (some x)):=by
   have mm (i:I):3*r.rootMultiplicity x≤M i:=by unfold M capM;rw [eq₀];exact Nat.le_add_left _ _
   have det (i j:I):X^(r.rootMultiplicity x)∣up w P Q (some x) i*dn Q (some x) j-
     dn Q (some x) i*up w P Q (some x) j:=by
    have d:=(taylor_power_dvd x _ _).mpr ((pow_rootMultiplicity_dvd r x).trans (sd.det i j))
    change _∣(shifted x) (P i*Q j-Q i*P j) at d
    rw [map_sub,map_mul,map_mul] at d
    exact d
   have c0:fee54 r (tariff8 c) (some x)=9*(r.rootMultiplicity x:ℝ):=by
    norm_num [fee54,order54,tariff8,free x rz]
   rw [c0]
   change Cover (kernel (up w P Q (some x)) (dn Q (some x)) M) (fun i=>(k (some x) i:ℝ)) _
   rw [eq₀]
   exact coverShared54 _ _ _ mm det (z.local_pair _)
  have ff:fixes w G J 1 e g B P Q k (some x):=by
   unfold fixes
   rw [eq₀]
   exact z.sharedFix54 (Nat.pos_of_ne_zero zero) sd nl hd (by omega) eq
  exact (z.inputs _ ff).bill co s
end Sheet
theorem sumOrder54 [IsAlgClosed L] (V:Finset L) (inc:r.roots.toFinset⊆V):
  (∑x∈places V,(order54 r x:ℝ))=(r.natDegree:ℝ):=by
  norm_cast
  rw [splitPlaces]
  exact (zero_add _).trans (sumRoot V r inc)
theorem sumEarn54 [IsAlgClosed L] [Fintype I] (V:Finset L) (inc:r.roots.toFinset⊆V)
  (k:Option L→ I→ℕ):
  massK V (earn54 r k)=massK V k+(Fintype.card I:ℝ)*(3*r.natDegree):=by
  unfold massK earn54
  simp only [Nat.cast_add,Nat.cast_mul,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,sumOrder54 V inc]
  norm_num
theorem sumFee54 [IsAlgClosed L] (V:Finset L) (inc:r.roots.toFinset⊆V) (f:Option L→ℝ):
  (∑x∈places V,fee54 r f x)=(∑x∈places V,f x)+9*r.natDegree:=by
  unfold fee54
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sumOrder54 V inc]
