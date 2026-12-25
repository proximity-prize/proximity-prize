import ProximityPrize.SubmissionBinaryLower.BlockDarbouxRank51
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
structure Block (K:Type) [Field K] where
 mid:BiPoly K
 e:BiPoly K
 top:BiPoly K
namespace Block
variable {s:Finset (FractionRing K[X])} {C:BiPoly K} {n i j:ℕ} (p:Block K)
def holds (p:Block K) (h:BiPoly K) (d:Hasse E) (s:Finset E) :=
 ∀ y∈s,V(y) p.e=V(y) p.mid*Z h d y^4+V(y) p.top*Z h d y^8
def cap (p:Block K) (n:ℕ) :=
 p.mid.natDegree≤ n∧p.e.natDegree≤ n∧p.top.natDegree≤ n
omit [CharP K 2] in
theorem dm {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ j) :
  (u*v).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add hu hv)
omit [CharP K 2] in
theorem da {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
  (u+v).natDegree≤ i:=(natDegree_add_le _ _).trans (max_le hu hv)
omit [CharP K 2] in
theorem ds {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
  (u-v).natDegree≤ i:=(natDegree_sub_le _ _).trans (max_le hu hv)
end Block
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
theorem oneRankWitness (r:Finset E) (q:∀y:E,y∈r→ Packet K M k)
  (room:r.card*k< finrank K M) :
  ∃u:M,u≠0∧∀y:E,∀hy:y∈r,(q y hy).pull u=0:=by
 let R : M→ₗ[K] ((y:r)→ Fin k→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
 have f:finrank K ((y:r)→ Fin k→ K)=r.card*k:=by
  simp[Module.finrank_pi_fintype]
 have low:R.ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt room)
 obtain ⟨u,hu,un⟩:=Submodule.exists_mem_ne_zero_of_ne_bot low
 exact ⟨u,un,fun y hy=>(q y hy).zero (congrFun (LinearMap.mem_ker.mp hu) (⟨y,hy⟩:r))⟩
theorem twoRankWitness (t r:Finset E) (p:∀y:E,y∈t→ Packet K M k)
  (q:∀y:E,y∈r→ Packet K M j)
  (room:t.card*k+r.card*j< finrank K M) :
  ∃u:M,u≠0∧(∀y:E,∀hy:y∈t,(p y hy).pull u=0) ∧
   (∀y:E,∀hy:y∈r,(q y hy).pull u=0):=by
 let L : M→ₗ[K] ((y:t)→ Fin k→ K) := LinearMap.pi (fun y:t=>(p y.val y.prop).obs)
 let R : M→ₗ[K] ((y:r)→ Fin j→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
 have f:finrank K (((y:t)→ Fin k→ K) × ((y:r)→ Fin j→ K))=t.card*k+r.card*j:=by
  simp[Module.finrank_prod,Module.finrank_pi_fintype]
 have low:(L.prod R).ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt room)
 obtain ⟨u,hu,un⟩:=Submodule.exists_mem_ne_zero_of_ne_bot low
 have a:L u=0:=congrArg Prod.fst (LinearMap.mem_ker.mp hu)
 have b:R u=0:=congrArg Prod.snd (LinearMap.mem_ker.mp hu)
 exact ⟨u,un,fun y hy=>(p y hy).zero (congrFun a (⟨y,hy⟩:t)),
  fun y hy=>(q y hy).zero (congrFun b (⟨y,hy⟩:r))⟩
end
section
def R51 (h f:BiPoly K):=C X*(f+X*dXBi h)+X*h
def S51 (h f:BiPoly K):=J51 h f (R51 h f)+(dXBi h)^2*R51 h f
def value51 (h f:BiPoly K) (d:Hasse E) (y:E):=Z h d y+V(y) (S51 h f)
theorem grad (p:Plane51 h f):dXBi (R51 h f)=f∧(R51 h f).derivative=h:=by
 constructor
 ·simp only[R51,dXBi_add,dXBi_mul,dxC,derivative_X,dxX,p.fx,dx2,map_one,
   zero_mul,mul_zero,zero_add,add_zero,one_mul,add_assoc]
  rw[CharTwo.add_self_eq_zero,add_zero]
 ·have e:(dXBi h).derivative=0:=by rw[←dxy,p.hy,dxzero]
  simp only[R51,derivative_C,map_add,derivative_mul,p.fy,e,derivative_X,p.hy,zero_mul,
   mul_zero,zero_add,one_mul,add_zero,CharTwo.add_self_eq_zero]
theorem closed (p:Plane51 h f):D51 h f (R51 h f)=0:=by
 rw[D51,(grad p).1,(grad p).2,mul_comm f h,CharTwo.add_self_eq_zero]
include N in
theorem evFirst (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  d.d1 (V(y) (R51 h f))=0:=by
 rw[(chain N y _).1,(grad p).1,(grad p).2,dy,mul_comm,CharTwo.add_self_eq_zero]
include N in
theorem evSecond (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  value51 h f d y =
   V(y) h^2*d.d2 (V(y) (R51 h f))+V(y) (dXBi h)^2*V(y) (R51 h f):=by
 have e:=evJ N y dy (R51 h f)
 rw[(grad p).2] at e
 rw[value51,S51,Z,map_add,map_mul,map_pow]
 linear_combination e
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
omit [CharP K 2] in
theorem mulScalar (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
include N in
theorem packValue {k:ℕ} (z:E) (zn:z≠0)
  (B:M→ E)
  (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (df:∀u,d.d1 (B u)=0)
  (cap:∀u,∃G:K[X],G.natDegree<2*k∧φ G=z^2*B u) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ B u=0:=by
 choose G ht eq using cap
 have inj:=IsFractionRing.injective K[X] E
 let L : M→ₗ[K] K[X]:={
  toFun :=G
  map_add':=by
   intro a b
   apply inj
   simp only[eq,add,map_add,mul_add]
  map_smul':=by
   intro a b
   apply inj
   rw[eq,sm,smul_eq_C_mul,map_mul,eq,RingHom.id_apply,mul_left_comm]
 }
 have nd (u:M):(L u).derivative=0:=by
  apply inj
  have e:=congrArg d.d1 (eq u)
  rw[N.map1,hasseDeriv_one,d.m1,d.sq1,df,mul_zero,zero_mul,add_zero] at e
  rw[map_zero]
  exact e
 refine ⟨⟨L,ht,nd⟩,?_⟩
 intro u hu
 change G u=0 at hu
 have e:=eq u
 rw[hu,map_zero] at e
 exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 zn)
include N in
theorem packetValue {k:ℕ} (kp:0< k) (B:M→ E)
  (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (df:∀u,d.d1 (B u)=0)
  (P T:K[X]) (pn:P≠0) (tn:T≠0)
  (cap:∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree)∧T^2∣G ∧
    φ G=φ P^2*B u) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ B u=0:=by
 have inj:=IsFractionRing.injective K[X] E
 have pp:=(_root_.map_ne_zero_iff φ inj).mpr pn
 have tt:=(_root_.map_ne_zero_iff φ inj).mpr tn
 refine packValue N (φ P/φ T) (div_ne_zero pp tt) B add sm df ?_
 ·intro u
  obtain ⟨G,ht,⟨H,rfl⟩,eq⟩:=cap u
  by_cases hn:H=0
  ·have e:=eq
   rw[hn,mul_zero,map_zero] at e
   have z:B u=0:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 pp)
   refine ⟨0,?_,by rw[map_zero,z,mul_zero]⟩
   rw[natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero 2 tn) hn,natDegree_pow] at ht
  refine ⟨H,by omega,?_⟩
  rw[map_mul,map_pow] at eq
  rw[div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 tt),mul_comm]
  exact eq
def paid {M:Type} (k:ℕ) (Q:M→ FractionRing K[X]) :=
 ∃P T:K[X],P≠0∧T≠0∧∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree) ∧
  T^2∣G∧φ G=φ P^2*Q u
include N in
theorem packetPair {k:ℕ} (kp:0< k) (y z:E)
  (dy:V(y) f=V(y) h*d.d1 y) (ny:V(y) h≠0) (dz:d.d1 z=0)
  (A B:M→ₗ[K] BiPoly K) (da:∀u,D51 h f (A u)=0) (db:∀u,D51 h f (B u)=0)
  (pay:paid k (fun u=>V(y) (A u)+V(y) (B u)*z)) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ V(y) (A u)+V(y) (B u)*z=0:=by
 obtain ⟨P,T,pn,tn,cap⟩:=pay
 refine packetValue N kp (fun u=>V(y) (A u)+V(y) (B u)*z) ?_ ?_ ?_ P T pn tn cap
 ·intro a b
  simp only[map_add,add_mul];ring
 ·intro a u
  simp only[map_smul,mulScalar,map_mul,evC];ring
 ·intro u
  have e (U:BiPoly K) (en:D51 h f U=0):d.d1 (V(y) U)=0:=by
   apply mul_left_cancel₀ ny
   rw[←evD N y dy,en,map_zero,mul_zero]
  rw[map_add,d.m1,e _ (da u),e _ (db u),dz,zero_mul,mul_zero,add_zero,add_zero]
include N in
theorem packetSingle {k:ℕ} (kp:0< k) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (ny:V(y) h≠0)
  (A:M→ₗ[K] BiPoly K) (da:∀u,D51 h f (A u)=0)
  (pay:paid k (fun u=>V(y) (A u))) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ V(y) (A u)=0:=by
 obtain ⟨P,T,pn,tn,cap⟩:=pay
 refine packetValue N kp (fun u=>V(y) (A u)) ?_ ?_ ?_ P T pn tn cap
 ·intro a b;simp only[map_add]
 ·intro a u;simp only[map_smul,mulScalar,map_mul,evC]
 ·intro u
  apply mul_left_cancel₀ ny
  rw[←evD N y dy,da u,map_zero,mul_zero]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
section
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
structure Five60 (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M] where
 mid : M→ₗ[K] BiPoly K
 e : M→ₗ[K] BiPoly K
 top : M→ₗ[K] BiPoly K
namespace Five60
variable (F:Five60 K M)
def shift (S:BiPoly K) (u:M):Block K :=
 ⟨F.mid u,F.e u+F.mid u*S^4+F.top u*S^8,F.top u⟩
def out (y X:E) (u:M):=V(y) (F.mid u)*X^4+V(y) (F.e u)+V(y) (F.top u)*X^8
def four (y:E) (u:M):=V(y) (F.mid u)
omit [FiniteDimensional K M] in
theorem ok (u:M) (q:∀y∈s,F.out y (value51 h f d y) u=0) :
  (F.shift (S51 h f) u).holds h d s:=by
 intro y ys
 have e:=q y ys
 simp only[shift,map_add,map_mul,map_pow]
 unfold out value51 at e
 generalize V(y) (S51 h f)=S at *
 generalize Z h d y=z at *
 generalize V(y) (F.mid u)=m at *
 generalize V(y) (F.top u)=t at *
 rw[show (z+S)^4=z^4+S^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (z+S)^8=z^8+S^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]] at e
 linear_combination e-(m*z^4+t*z^8)*CharTwo.two_eq_zero (R:=E)
def faithful := ∀u,F.mid u=0→ F.e u=0→ F.top u=0→ u=0
def flat (h f:BiPoly K) := ∀u,D51 h f (F.mid u)=0
omit [CharP K 2] [FiniteDimensional K M] in
theorem shiftInj (S:BiPoly K) (inj:F.faithful) (u:M)
  (m:(F.shift S u).mid=0) (e:(F.shift S u).e=0) (t:(F.shift S u).top=0):u=0:=by
 change F.mid u=0 at m
 change F.top u=0 at t
 simp only[shift,m,t,zero_mul,add_zero] at e
 exact inj u m e t
end Five60
end
namespace Grove
section
def Budget (K:Type) [Field K] {M:Type} [AddCommGroup M] [Module K M] (n:ℕ) (P:M→ Prop) :=
 ∃ U:Submodule K M,finrank K M≤ finrank K U+n∧∀ u∈U,P u
namespace Budget
variable {i j:ℕ} {P Q:M→ Prop}
omit [CharP K 2] [FiniteDimensional K M] in
theorem map (p:Budget K i P) (h:∀u,P u→ Q u):Budget K i Q:=by
 obtain ⟨U,a,b⟩:=p
 exact ⟨U,a,fun u hu=>h u (b u hu)⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem free (h:∀u,P u):Budget K 0 P:=by
 exact ⟨⊤,by simp,fun u _=>h u⟩
omit [CharP K 2] in
theorem add (p:Budget K i P) (q:Budget K j Q) :
  Budget K (i+j) (fun u=>P u∧Q u):=by
 obtain ⟨U,a,b⟩:=p
 obtain ⟨W,c,e⟩:=q
 have:=Submodule.finrank_sup_add_finrank_inf_eq U W
 have h:=(U⊔W).finrank_le
 exact ⟨U⊓W,by omega,fun u hu=>⟨b u hu.1,e u hu.2⟩⟩
omit [CharP K 2] in
theorem all {I:Type} {p:I→ M→ Prop} {n:I→ℕ} (s:Finset I) (h:∀i∈s,Budget K (n i) (p i)) :
  Budget K (∑i∈s,n i) (fun u=>∀i∈s,p i u):=by
 induction s using Finset.induction_on with
 | empty => rw[Finset.sum_empty]; exact free (by simp)
 | @insert i s hi ih =>
  rw[Finset.sum_insert hi]
  refine ((h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))).map ?_
  intro u hu j hj
  rcases Finset.mem_insert.mp hj with rfl|v
  ·exact hu.1
  exact hu.2 j v
omit [CharP K 2] in
theorem tests (J:Type) [Fintype J] (f:J→ M→ₗ[K] K) :
  Budget K (Fintype.card J) (fun u=>∀j,f j u=0):=by
 let L:=LinearMap.pi f
 have h:=L.range.finrank_le
 rw[Module.finrank_pi] at h
 have e:=L.finrank_range_add_finrank_ker
 exact ⟨L.ker,by omega,fun u hu j=>congrFun (LinearMap.mem_ker.mp hu) j⟩
end Budget
def tri (d:ℕ):=d*(d+1)/2
theorem triEq (d:ℕ):(∑i∈Finset.range d,(d-i))=tri d:=by
 have z:(∑i∈Finset.range d,(d-i))+(∑i∈Finset.range d,i)=d*d:=by
  rw[←Finset.sum_add_distrib,Finset.sum_congr rfl
   (fun i h=>Nat.sub_add_cancel (Finset.mem_range.mp h).le),Finset.sum_const,
   Finset.card_range,smul_eq_mul]
 have e:=Finset.sum_range_id_mul_two d
 have q:d*(d-1)+d=d*d:=by
  cases d
  ·simp
  ·simp only[Nat.add_sub_cancel]
   ring
 unfold tri
 rw[mul_add,mul_one]
 omega
end
section
def chart (P:K[X]) (k:ℕ) : BiPoly K→ₗ[K] BiPoly K where
 toFun :=fun A=>A.comp (C P+C (X^k)*X)
 map_add':=fun _ _=>add_comp
 map_smul':=fun a b=>smul_comp a b _
omit [CharP K 2] in
theorem chartApply (P:K[X]) (k:ℕ) (A:BiPoly K) :
  chart P k A=A.comp (C P+C (X^k)*X):=rfl
omit [CharP K 2] in
theorem chartMul (P:K[X]) (k:ℕ) (A B:BiPoly K) :
  chart P k (A*B)=chart P k A*chart P k B:=mul_comp _ _ _
omit [CharP K 2] in
theorem chartPow (P:K[X]) (k:ℕ) (A:BiPoly K) (n:ℕ) :
  chart P k (A^n)=(chart P k A)^n:=pow_comp _ _ _
omit [CharP K 2] in
theorem scaled (A:BiPoly K) (p:K[X]) (i:ℕ) :
  (A.comp (C p*X)).coeff i=p^i*A.coeff i:=by
 induction A using Polynomial.induction_on' with
 | add A B h g =>rw[add_comp,coeff_add,h,g,coeff_add,mul_add]
 | monomial j a =>
  rw[←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
   ←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split_ifs with h
  ·subst j;ring
  ·rw[mul_zero]
omit [CharP K 2] in
theorem chartStep (A:BiPoly K) (P:K[X]) (k i:ℕ) :
  (chart P (k+1) A).coeff i=X^i*(chart P k A).coeff i:=by
 rw[←scaled,chartApply,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  pow_succ,map_mul,mul_assoc]
def order (P:K[X]) (k d:ℕ) (A:BiPoly K):=C (X^d)∣chart P k A
def sees (P:K[X]) (k d:ℕ) (A:BiPoly K):=order P k (2*d) A
omit [CharP K 2] in
theorem order_iff (P:K[X]) (k d:ℕ) (A:BiPoly K) :
  order P k d A↔∀i,X^d∣(chart P k A).coeff i:=C_dvd_iff_dvd_coeff _ _
omit [CharP K 2] in
theorem rebase (P Q:K[X]) (k d:ℕ) (A:BiPoly K) (share:X^k∣Q-P) :
  order P k d A → order Q k d A:=by
 obtain ⟨z,eq⟩:=share
 rintro ⟨w,e⟩
 refine ⟨w.comp (C z+X),?_⟩
 have t:=congrArg (fun q:BiPoly K=>q.comp (C z+X)) e
 rw[mul_comp,C_comp,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  mul_add,←add_assoc,←map_mul,←map_add,←eq,add_sub_cancel] at t
 exact t
