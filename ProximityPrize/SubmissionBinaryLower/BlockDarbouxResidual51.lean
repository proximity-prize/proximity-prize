import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open scoped Classical BigOperators
variable {I Γ:Type} [Fintype I]
def centerCap52 (e:ℕ):ℝ:=if e=16 then 181/10 else 391/20
/- Retain the mass carried by the additional root in the centered
  potential. The spare quadratic term pays for a weight of ten. -/
private theorem rem53 (u z W K b e:ℝ) (un:0≤u) (zn:0≤z) (zt:z≤1)
  (kw:K≤4*u) (ka:K≤4*W) (kb:b≤4*z) (ad:2*u*(W+z)+K≤e*u) (ee:e≤17):
  -187/90*u+13/18*K+3/2*b-8/9*u*z≤6:=by
 have mz:=mul_nonneg un zn
 have t:u*K+2*K≤34*u:=by
  linarith only [mul_le_mul_of_nonneg_left ka un,ad,mz,mul_le_mul_of_nonneg_right ee un]
 by_cases sm:u≤36/5
 ·by_cases sg:0≤6-8/9*u
  ·linarith only [mul_le_mul_of_nonneg_left zt sg,kb,kw,un]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sg) zn,kb,kw,sm]
 have neg:=mul_nonpos_of_nonpos_of_nonneg (by linarith only [sm]:6-8/9*u≤0) zn
 have hi:K≤34:=by
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h.le un,h,t]
 by_cases med:u≤10
 ·linarith only [mul_le_mul_of_nonneg_right med (sub_nonneg.mpr hi),t,kb,sm,neg]
 linarith only [hi,kb,med,neg]
private theorem centerBill51 {e:ℕ} (ee:e=16∨e=17) {D:I→I→ℝ} (sym:∀i j,D i j=D j i)
  (v w a k:I→ℝ) (u res s:ℝ)
  (un:0≤u) (bound:s*Fintype.card I≤centerCap52 e)
  (ev:∀i,potential D v i=a i) (ew:∀i,potential D w i=u)
  (le:∀i,w i≤v i)
  (kw:∑i,k i*w i≤4*u) (ka:∑i,k i*w i≤4*(∑i,w i))
  (mt:(∑i,v i)-(∑i,w i)≤1)
  (kv:(∑i,k i*v i)-(∑i,k i*w i)≤4*((∑i,v i)-(∑i,w i)))
  (ex:∑i,(2*a i+k i)*w i≤(e:ℝ)*u)
  (raw:∑i,(2*a i+k i)*v i≤res-(e:ℝ)*u+∑i,(2*a i+k i)*w i)
  (cov:Cover D (fun i=>(5/2)*k i) 100):
  2*s*(∑i,(4*a i+(5/2)*k i))≤8*res+148+s^2*(∑i,∑j,D i j):=by
 have cross:(∑i,a i*w i)=u*(∑i,v i):=by
  simp only [←ev,potential,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ew j]
  unfold potential
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [sym i j]
  ring
 have mass:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun i _=>le i) un
 have cost:∑i,(2*(a i-2/3*u)+(5/2)*k i)*(v i-2/3*w i)≤res-(2/3)*centerCap52 e*u+6:=by
  have ident:(∑i,(2*(a i-2/3*u)+(5/2)*k i)*(v i-2/3*w i))=
    (∑i,(2*a i+k i)*v i) - 4/3*(∑i,a i*w i) - 4/3*u*(∑i,v i)+(8/9*u)*(∑i,w i) +
    3/2*(∑i,k i*v i)-5/3*(∑i,k i*w i):=by
   simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i _
   ring
  have ex':(∑i,(2*a i+k i)*w i)=2*(∑i,a i*w i)+(∑i,k i*w i):=by
   simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  have t:=rem53 u ((∑i,v i)-(∑i,w i)) (∑i,w i) _ _ (e:ℝ) un
   (sub_nonneg.mpr (Finset.sum_le_sum (fun i _=>le i))) mt kw ka kv
   (by linarith only [ex,ex',cross]) (by rcases ee with rfl|rfl<;>norm_num)
  rcases ee with rfl|rfl<;>norm_num [centerCap52] at ex raw t ⊢ <;>
   linarith only [ident,raw,ex,ex',cross,t,un]
 have center (i:I):potential D (fun j=>v j-2/3*w j) i=a i-2/3*u:=by
  rw [←ev i,←ew i]
  simp only [potential,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
 have h:=bill (a:=fun i=>a i-2/3*u) sym _ center cost cov s
 have hsum:(∑i,(4*(a i-2/3*u)+(5/2)*k i))=
   (∑i,(4*a i+(5/2)*k i))-8/3*u*(Fintype.card I:ℝ):=by
  rw [show 8/3*u*(Fintype.card I:ℝ)=∑_i:I,8/3*u by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 rw [hsum] at h
 linarith only [h,mul_le_mul_of_nonneg_right bound un]
def capTwo54 (e:ℕ):ℝ:=if e=18 then 23 else 24
private theorem centerBill54 {e:ℕ} (ee:e=18∨e=19) {D:I→I→ℝ} (sym:∀i j,D i j=D j i)
  (v w a k:I→ℝ) (u res s:ℝ)
  (un:0≤u) (bound:s*Fintype.card I≤capTwo54 e)
  (ev:∀i,potential D v i=a i) (ew:∀i,potential D w i=u)
  (le:∀i,w i≤v i)
  (kw:∑i,k i*w i≤4*u) (ka:∑i,k i*w i≤4*(∑i,w i))
  (mt:(∑i,v i)-(∑i,w i)≤2)
  (kv:(∑i,k i*v i)-(∑i,k i*w i)≤4*((∑i,v i)-(∑i,w i)))
  (ex:∑i,(2*a i+k i)*w i≤(e:ℝ)*u)
  (raw:∑i,(2*a i+k i)*v i≤res-(e:ℝ)*u+∑i,(2*a i+k i)*w i)
  (cov:Cover D (fun i=>(3/2)*k i) 36):
  2*s*(∑i,(4*a i+(3/2)*k i))≤8*res+68+s^2*(∑i,∑j,D i j):=by
 have cross:(∑i,a i*w i)=u*(∑i,v i):=by
  simp only [←ev,potential,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ew j]
  unfold potential
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [sym i j]
  ring
 have mass:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun i _=>le i) un
 have cost:∑i,(2*(a i-1/2*u)+(3/2)*k i)*(v i-1/2*w i)≤res-(1/2)*capTwo54 e*u+4:=by
  have ident:(∑i,(2*(a i-1/2*u)+(3/2)*k i)*(v i-1/2*w i))=
    (∑i,(2*a i+k i)*v i) - (∑i,a i*w i) - u*(∑i,v i)+(1/2*u)*(∑i,w i) +
    1/2*(∑i,k i*v i)-3/4*(∑i,k i*w i):=by
   simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i _
   ring
  have ex':(∑i,(2*a i+k i)*w i)=2*(∑i,a i*w i)+(∑i,k i*w i):=by
   simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rcases ee with rfl|rfl<;>norm_num [capTwo54] at ex raw ⊢ <;>
   linarith only [ident,raw,ex,ex',cross,mass,kw,kv,mt,un]
 have center (i:I):potential D (fun j=>v j-1/2*w j) i=a i-1/2*u:=by
  rw [←ev i,←ew i]
  simp only [potential,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
 have h:=bill (a:=fun i=>a i-1/2*u) sym _ center cost cov s
 have hsum:(∑i,(4*(a i-1/2*u)+(3/2)*k i))=
   (∑i,(4*a i+(3/2)*k i))-2*u*(Fintype.card I:ℝ):=by
  rw [show 2*u*(Fintype.card I:ℝ)=∑_i:I,2*u by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 rw [hsum] at h
 linarith only [h,mul_le_mul_of_nonneg_right bound un]
namespace Paths
variable {F:Type} [Fintype F] (p:Paths Γ) (y:I→Γ)
private theorem charged51 {q:I→ℝ} {a:Γ} {price:ℝ} (h:p.hit y q a price F):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a)∧(∑i,v i)≤1 ∧
    ∑i,q i*v i≤ price:=by
 obtain ⟨v,vn,ve,ub,mass⟩:=p.root y a
 obtain ⟨b,β,bn,w,hr⟩:=h
 refine ⟨v,vn,ve,mass,?_⟩
 calc
  _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
   apply Finset.sum_le_sum
   intro i _
   rcases (vn i).eq_or_lt with qi|qi
   ·simp [←qi]
   have positive:0<p.d a (y i):=by
    rw [p.sym,←ve]
    exact lt_of_lt_of_le (mul_pos (p.self _) qi) (Finset.single_le_sum
     (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
     (Finset.mem_univ _))
   exact mul_le_mul_of_nonneg_right (w i positive) qi.le
  _≤b + ∑l,p.d a (β l):=by
   simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
   apply add_le_add (mul_le_of_le_one_right bn mass)
   rw [Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   simpa only [run,p.sym (β l)] using ub (β l)
  _≤_:=hr
theorem centered51 {e:ℕ} (ee:e=16∨e=17) {k a:I→ℝ} {res u cost:ℝ} (α:Γ)
  (un:0≤u) (ae:∀i,a i=u+p.d (y i) α)
  (hf:p.hit y (fun i=>2*a i+k i) α cost (Fin e))
  (vert:0<u→∃β:Fin e→Γ,p.basal y (fun i=>2*a i+k i) β)
  (rc:u*e+cost≤res)
  (cov:Cover (fun i j=>p.d (y i) (y j)) (fun i=>(5/2)*k i) 100)
  (kl:∀i,k i≤4)
  (sd:∀w:I→ℝ,(∀i,0≤w i)→(∀i,p.run y w (y i)=u)→∑i,k i*w i≤4*u)
  (s:ℝ) (small:s*Fintype.card I≤centerCap52 e):
  2*s*(∑i,(4*a i+(5/2)*k i))≤8*res+148+s^2*(∑i,∑j,p.d (y i) (y j)):=by
 obtain ⟨w,wn,we,wt⟩:∃w:I→ℝ,(∀i,0≤w i)∧(∀i,p.run y w (y i)=u)∧
    (∑i,(2*a i+k i)*w i)≤(e:ℝ)*u:=by
  rcases un.eq_or_lt with ue|up
  ·exact ⟨fun _=>0,by simp,by simp [run,←ue],by simp [←ue]⟩
  obtain ⟨β,hb⟩:=vert up
  obtain ⟨w,wn,we,_,wt⟩:=p.absorbZeroPlus y hb
  refine ⟨fun i=>w i*u,fun i=>mul_nonneg (wn i) un,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using congrArg (·*u) (we i)
  ·simpa only [←mul_assoc,←Finset.sum_mul,Fintype.card_fin] using
     mul_le_mul_of_nonneg_right wt un
 obtain ⟨z,zn,ze,mass,zt⟩:=p.charged51 y hf
 refine centerBill51 ee (fun i j=>p.sym (y i) (y j)) (fun i=>w i+z i)
  w a k u res s un small ?_ we (fun i=>le_add_of_nonneg_right (zn i)) (sd w wn we) ?_ ?_ ?_ wt ?_ cov
 ·intro i
  rw [ae,←we i,←ze i]
  simp only [potential,run,mul_add,Finset.sum_add_distrib]
 ·rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (kl i) (wn i))
 ·simp only [Finset.sum_add_distrib,add_sub_cancel_left]
  exact mass
 ·simp only [mul_add,Finset.sum_add_distrib,add_sub_cancel_left]
  have le:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_right (kl i) (zn i)
  rw [← Finset.mul_sum] at le
  exact le
 ·simp only [mul_add,Finset.sum_add_distrib]
  linarith only [rc,zt]
theorem centered54 {e:ℕ} (ee:e=18∨e=19) {k a:I→ℝ} {res u:ℝ} {cost:Fin 2→ℝ} (α:Fin 2→Γ)
  (un:0≤u) (ae:∀i,a i=u+∑j,p.d (y i) (α j))
  (hf:∀j,p.hit y (fun i=>2*a i+k i) (α j) (cost j) (Fin e))
  (vert:0<u→∃β:Fin e→Γ,p.basal y (fun i=>2*a i+k i) β)
  (rc:u*e+(∑j,cost j)≤res)
  (cov:Cover (fun i j=>p.d (y i) (y j)) (fun i=>(3/2)*k i) 36)
  (kl:∀i,k i≤4)
  (sd:∀w:I→ℝ,(∀i,0≤w i)→(∀i,p.run y w (y i)=u)→∑i,k i*w i≤4*u)
  (s:ℝ) (small:s*Fintype.card I≤capTwo54 e):
  2*s*(∑i,(4*a i+(3/2)*k i))≤8*res+68+s^2*(∑i,∑j,p.d (y i) (y j)):=by
 obtain ⟨w,wn,we,wt⟩:∃w:I→ℝ,(∀i,0≤w i)∧(∀i,p.run y w (y i)=u)∧
    (∑i,(2*a i+k i)*w i)≤(e:ℝ)*u:=by
  rcases un.eq_or_lt with ue|up
  ·exact ⟨fun _=>0,by simp,by simp [run,←ue],by simp [←ue]⟩
  obtain ⟨β,hb⟩:=vert up
  obtain ⟨w,wn,we,_,wt⟩:=p.absorbZeroPlus y hb
  refine ⟨fun i=>w i*u,fun i=>mul_nonneg (wn i) un,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using congrArg (·*u) (we i)
  ·simpa only [←mul_assoc,←Finset.sum_mul,Fintype.card_fin] using
     mul_le_mul_of_nonneg_right wt un
 obtain ⟨z₀,zn₀,ze₀,mass₀,zt₀⟩:=p.charged51 y (hf 0)
 obtain ⟨z₁,zn₁,ze₁,mass₁,zt₁⟩:=p.charged51 y (hf 1)
 let z:=fun i=>z₀ i+z₁ i
 have zn (i:I):0≤z i:=add_nonneg (zn₀ i) (zn₁ i)
 have mass:(∑i,z i)≤2:=by simp only [z,Finset.sum_add_distrib];linarith only [mass₀,mass₁]
 have zt:(∑i,(2*a i+k i)*z i)≤∑j,cost j:=by
  simp only [z,mul_add,Finset.sum_add_distrib,Fin.sum_univ_two] at zt₀ zt₁ ⊢
  exact add_le_add zt₀ zt₁
 refine centerBill54 ee (fun i j=>p.sym (y i) (y j)) (fun i=>w i+z i)
  w a k u res s un small ?_ we (fun i=>le_add_of_nonneg_right (zn i)) (sd w wn we) ?_ ?_ ?_ wt ?_ cov
 ·intro i
  rw [ae,←we i,Fin.sum_univ_two,←ze₀ i,←ze₁ i]
  simp only [potential,run,z,mul_add,Finset.sum_add_distrib]
 ·rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (kl i) (wn i))
 ·simp only [Finset.sum_add_distrib,add_sub_cancel_left]
  exact mass
 ·simp only [mul_add,Finset.sum_add_distrib,add_sub_cancel_left]
  have le:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_right (kl i) (zn i)
  rw [← Finset.mul_sum] at le
  exact le
 ·simp only [mul_add,Finset.sum_add_distrib]
  linarith only [rc,zt]
end Paths
open Polynomial
open B6407Prefix.Jet49
variable {L:Type} [Field L] [CharP L 2]
namespace Inputs
variable {g B:L[X][X]} {P Q:I→ L[X]} {a k M:I→ℕ}
local notation "ι" => emb L
theorem fourActive51 [Infinite L] {e:ℕ} (ee:e=16∨e=17) (v:Inputs g B 1 e P Q a k M) (pos:∀i,0<M i)
  (cov:Cover (kernel P Q M) (fun i=>(5/2)*(k i:ℝ)) 100)
  (kl:∀i,k i≤4)
  (pair:∀i,0<k i→∀j,(k j:ℝ)≤4*kernel P Q M i j)
  (s:ℝ) (small:s*Fintype.card I≤centerCap52 e):
  2*s*(∑i,(4*(a i:ℝ)+(5/2)*k i))≤
   8*((resultant g B 1 e).rootMultiplicity 0:ℝ)+148+s^2*(∑i,∑j,kernel P Q M i j):=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have low:=v.exacts m pos h rp mr
 have gg:= (credit h r v.bd v.rn).2.ge
 have hf:=v.chargeRoot m pos h r rp mr
 simp only [Fin.sum_univ_one,Fintype.card_fin] at low gg
 rw [eq] at cov ⊢
 refine (Point.paths m).centered51 (ee:=ee) (a:=fun i=>(a i:ℝ)) (k:=fun i=>(k i:ℝ))
  (v.tag m pos) (h.points R rp 0) h.nn low (hf 0)
  (v.chargeVert m pos h rp mr) gg cov (fun i=>by exact_mod_cast kl i) ?_ s small
 intro w wn we
 by_cases ex:∃i,0<k i
 ·obtain ⟨i,hi⟩:=ex
  have le:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_right (pair i hi j) (wn j)
  rw [eq] at le
  simp only [mul_assoc,←Finset.mul_sum] at le
  exact le.trans_eq (congrArg (4*·) (we i))
 have n (i:I):k i=0:=Nat.eq_zero_of_not_pos fun p=>ex ⟨i,p⟩
 simpa [n] using mul_nonneg (by norm_num:(0:ℝ)≤4) h.nn
theorem fourBill51 [Infinite L] {e:ℕ} (ee:e=16∨e=17) (v:Inputs g B 1 e P Q a k M)
  (cov:Cover (kernel P Q M) (fun i=>(5/2)*(k i:ℝ)) 100)
  (kl:∀i,k i≤4)
  (pair:∀i,0<k i→∀j,(k j:ℝ)≤4*kernel P Q M i j)
  (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤centerCap52 e):
  2*s*(∑i,(4*(a i:ℝ)+(5/2)*k i))≤
   8*((resultant g B 1 e).rootMultiplicity 0:ℝ)+148+s^2*(∑i,∑j,kernel P Q M i j):=by
 let p:=fun i=>0< M i
 let _:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬p i):4*(a i:ℝ)+(5/2)*(k i:ℝ)=0:=by
  have hc:=v.cap i
  rw [zero i hi] at hc
  simp [show a i=0 by omega,show k i=0 by omega]
 have sn' (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
  simp [kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
  trim p _ (fun j hj=>by simp [kernel,zero j hj])
 rw [trim p _ sm,trim p _ sn']
 simp only [se]
 refine (v.restrict p).fourActive51 ee (fun i=>i.property) (cov.restrict p)
  (fun i=>kl i.val) (fun i h j=>pair i.val h j.val) s ?_
 exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_subtype_le p)) sn).trans small
theorem twoActive54 [Infinite L] {e:ℕ} (ee:e=18∨e=19) (v:Inputs g B 2 e P Q a k M) (pos:∀i,0<M i)
  (cov:Cover (kernel P Q M) (fun i=>(3/2)*(k i:ℝ)) 36)
  (kl:∀i,k i≤4)
  (pair:∀i,0<k i→∀j,(k j:ℝ)≤4*kernel P Q M i j)
  (s:ℝ) (small:s*Fintype.card I≤capTwo54 e):
  2*s*(∑i,(4*(a i:ℝ)+(3/2)*k i))≤
   8*((resultant g B 2 e).rootMultiplicity 0:ℝ)+68+s^2*(∑i,∑j,kernel P Q M i j):=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have low:=v.exacts m pos h rp mr
 have gg:= (credit h r v.bd v.rn).2.ge
 have hf:=v.chargeRoot m pos h r rp mr
 rw [eq] at cov ⊢
 refine (Point.paths m).centered54 (ee:=ee) (a:=fun i=>(a i:ℝ)) (k:=fun i=>(k i:ℝ))
  (cost:=fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (v.tag m pos) (h.points R rp) h.nn low hf
  (v.chargeVert m pos h rp mr) (by simpa using gg) cov (fun i=>by exact_mod_cast kl i) ?_ s small
 intro w wn we
 by_cases ex:∃i,0<k i
 ·obtain ⟨i,hi⟩:=ex
  have le:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_right (pair i hi j) (wn j)
  rw [eq] at le
  simp only [mul_assoc,←Finset.mul_sum] at le
  exact le.trans_eq (congrArg (4*·) (we i))
 have n (i:I):k i=0:=Nat.eq_zero_of_not_pos fun p=>ex ⟨i,p⟩
 simpa [n] using mul_nonneg (by norm_num:(0:ℝ)≤4) h.nn
theorem twoBill54 [Infinite L] {e:ℕ} (ee:e=18∨e=19) (v:Inputs g B 2 e P Q a k M)
  (cov:Cover (kernel P Q M) (fun i=>(3/2)*(k i:ℝ)) 36)
  (kl:∀i,k i≤4)
  (pair:∀i,0<k i→∀j,(k j:ℝ)≤4*kernel P Q M i j)
  (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤capTwo54 e):
  2*s*(∑i,(4*(a i:ℝ)+(3/2)*k i))≤
   8*((resultant g B 2 e).rootMultiplicity 0:ℝ)+68+s^2*(∑i,∑j,kernel P Q M i j):=by
 let p:=fun i=>0< M i
 let _:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬p i):4*(a i:ℝ)+(3/2)*(k i:ℝ)=0:=by
  have hc:=v.cap i
  rw [zero i hi] at hc
  simp [show a i=0 by omega,show k i=0 by omega]
 have sn' (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
  simp [kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
  trim p _ (fun j hj=>by simp [kernel,zero j hj])
 rw [trim p _ sm,trim p _ sn']
 simp only [se]
 refine (v.restrict p).twoActive54 ee (fun i=>i.property) (cov.restrict p)
  (fun i=>kl i.val) (fun i h j=>pair i.val h j.val) s ?_
 exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_subtype_le p)) sn).trans small
end Inputs
theorem oneLayer51 {P Q:I→ L[X]} {M k:I→ℕ} {x:L}
  (mk:∀i,k i≤M i)
  (ke:∀i,k i=if (P i).eval 0=x*(Q i).eval 0 then 4 else 0)
  (i:I) (hi:0<k i) (j:I):
  (k j:ℝ)≤4*kernel P Q M i j:=by
 have h:(P i).eval 0=x*(Q i).eval 0:=by
  by_contra h
  simp [ke,h] at hi
 have i0:4≤M i:=by simpa [ke,h] using mk i
 by_cases e:(P j).eval 0=x*(Q j).eval 0
 ·have j0:4≤M j:=by simpa [ke,e] using mk j
  have n:(P i*Q j-Q i*P j).eval 0=0:=by
   rw [eval_sub,eval_mul,eval_mul,e,h]
   ring
  have r:1≤kernel P Q M i j:=by
   unfold kernel
   split
   ·exact_mod_cast (show 1≤min (M i) (M j) by omega)
   rename_i pn
   have o:1≤(P i*Q j-Q i*P j).rootMultiplicity 0:=by
    rw [le_rootMultiplicity_iff pn,pow_one,C_0,sub_zero,X_dvd_iff,coeff_zero_eq_eval_zero]
    exact n
   exact_mod_cast (show 1≤min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0) by omega)
  rw [ke,if_pos e]
  norm_num
  linarith
 ·rw [ke,if_neg e]
  unfold kernel
  split<;>positivity
def lift8 (c:L→ℕ) (x:L):ℕ:=if c x=4 then 10 else c x
def tariff8 (c:L→ℕ):Option L→ℝ
 | none=>0
 | some x=>if c x=4 then 148 else (c x:ℝ)^2
namespace Sheet
variable {w G J e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (z:Sheet w G J 1 e g B P Q)
include z in
theorem lift8Bill [IsAlgClosed L] (ee:e=16∨e=17) (V:Finset L)
  (inc:∀i,(form g 1 (P i) (Q i)).roots.toFinset⊆V)
  (α:L→L) (c:L→ℕ) (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤centerCap52 e)
  (fix:∀x,fixes w G J 1 e g B P Q (wage P Q α c) x):
  2*s*(4*massV G 1 Q+massK V (wage P Q α (lift8 c)))≤
    8*((↑(e:ℕ):ℝ)*G+↑(1:ℕ)*(J:ℝ)-↑(1:ℕ)*↑(e:ℕ)*(w:ℝ))+(∑x∈places V,tariff8 c x)+
     s^2*(2*massV G 1 Q+massK V (wage P Q α (lift8 c))+areaD w Q):=by
 apply z.combine V inc (wage P Q α (lift8 c)) (tariff8 c) s
 intro x _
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
end Sheet
def lift6 (c:L→ℕ) (x:L):ℕ:=if c x=4 then 6 else c x
def tariff6 (c:L→ℕ):Option L→ℝ
 | none=>0
 | some x=>if c x=4 then 68 else (c x:ℝ)^2
namespace Sheet
variable {w G J e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (z:Sheet w G J 2 e g B P Q)
include z in
theorem lift6Bill [IsAlgClosed L] (ee:e=18∨e=19) (V:Finset L)
  (inc:∀i,(form g 2 (P i) (Q i)).roots.toFinset⊆V)
  (α:L→L) (c:L→ℕ) (s:ℝ) (sn:0≤s) (small:s*Fintype.card I≤capTwo54 e)
  (fix:∀x,fixes w G J 2 e g B P Q (wage P Q α c) x):
  2*s*(4*massV G 2 Q+massK V (wage P Q α (lift6 c)))≤
    8*((↑(e:ℕ):ℝ)*G+↑(2:ℕ)*(J:ℝ)-↑(2:ℕ)*↑(e:ℕ)*(w:ℝ))+(∑x∈places V,tariff6 c x)+
     s^2*(2*massV G 2 Q+massK V (wage P Q α (lift6 c))+areaD w Q):=by
 apply z.combine V inc (wage P Q α (lift6 c)) (tariff6 c) s
 intro x _
 have cov:=z.cover_all α (lift6 c) x
 by_cases no:∀l,x=some l→c l≠4
 ·have eq:wage P Q α (lift6 c) x=wage P Q α c x:=by
   cases x with
   | none=>rfl
   | some l=>funext i;simp only [wage,lift6,no l rfl,↓reduceIte]
  have cost:tariff6 c x=wageCost (lift6 c) x:=by
   cases x with
   | none=>rfl
   | some l=>simp only [tariff6,wageCost,lift6,no l rfl,↓reduceIte]
  rw [cost]
  let m:=wage P Q α (lift6 c)
  have corr:fixes w G J 2 e g B P Q m x:=by
   unfold m fixes
   rw [eq]
   exact fix x
  exact (z.inputs x corr).bill cov s
 push Not at no
 obtain ⟨l,rfl,low⟩:=no
 let k:=wage P Q α c (some l)
 let k':=wage P Q α (lift6 c) (some l)
 let M:=capM w G 2 g P Q (wage P Q α (lift6 c)) (some l)
 have le (i:I):k i≤k' i:=by
  simp only [k,k',wage,lift6,low,↓reduceIte]
  split<;>decide
 have v:=z.inputs _ (fix (some l))
 have r:Inputs (chart w G g (some l)) (chart w J B (some l)) 2 e
   (up w P Q (some l)) (dn Q (some l)) (valueG w G 2 g P Q (some l)) k M:=
  {v with cap:=fun i=>Nat.add_le_add_left (le i) _}
 have real_eq (i:I):(k' i:ℝ)=(3/2)*(k i:ℝ):=by
  simp only [k,k',wage,lift6,low,↓reduceIte]
  split<;>norm_num
 have same:(fun i=>(3/2)*(k i:ℝ))=fun i=>(k' i:ℝ):=funext fun i=>(real_eq i).symm
 have cover:Cover (kernel (up w P Q (some l)) (dn Q (some l)) M) (fun i=>(3/2)*(k i:ℝ)) 36:=by
  rw [same,show (36:ℝ)=wageCost (lift6 c) (some l) by norm_num [wageCost,lift6,low]]
  exact cov
 have cap (i:I):k i≤4:=by simp only [k,wage,low];split<;>decide
 have gain:=r.twoBill54 ee cover cap (oneLayer51 (fun i=>(le i).trans (Nat.le_add_left _ _))
   (x:=α l) (by intro i;simp only [up,dn,k,wage,low,uni,taylor_eval,zero_add])) s sn small
 rw [show tariff6 c (some l)=68 by simp [tariff6,low]]
 simp_rw [←real_eq] at gain
 exact gain
