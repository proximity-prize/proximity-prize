import ProximityPrize.SubmissionBinaryLower.BlockDarbouxChart51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
def look (f:M→ₗ[K] BiPoly K) (P:K[X]) (k i j:ℕ):M→ₗ[K] K where
  toFun:=fun u=>((chart P k (f u)).coeff i).coeff j
  map_add':=by intro u v;simp only [map_add,coeff_add]
  map_smul':=by
    intro a u
    rw [map_smul,map_smul,mulScalar,coeff_C_mul,coeff_C_mul,RingHom.id_apply,smul_eq_mul]
theorem zeroOdd (A:BiPoly K) (i:ℕ) (odd:Odd i):(A^2).coeff i=0:=by
  obtain ⟨j,rfl⟩:=odd
  have t:=congrArg (·.coeff (2*j)) (sqdy A)
  rw [coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
    show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
  exact t
theorem zeroOddX (A:BiPoly K) (i j:ℕ) (odd:Odd j):((A^2).coeff i).coeff j=0:=by
  obtain ⟨u,rfl⟩:=odd
  have e:=congrArg (·.coeff i) (sqdx A)
  rw [coeff_dXBi,coeff_zero] at e
  have t:=congrArg (·.coeff (2*u)) e
  rw [coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
    show Nat.succ (2*u)%2=1 by omega,Nat.cast_one,mul_one] at t
  exact t
omit [CharP K 2] in
theorem slope (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ):
    Budget K (tri (n-d)) (fun u=>∀i∈Finset.range (n-d),∀j:Fin (n-d-i),
      look f P k (2*i) (2*(j.val+d)) u=0):=by
  rw [←triEq]
  apply Budget.all
  intro i _
  have t:=Budget.tests (Fin (n-d-i)) (fun j=>look f P k (2*i) (2*(j.val+d)))
  rw [Fintype.card_fin] at t
  exact t
theorem descent (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ)
    (sq:∀u,∃A:BiPoly K,f u=A^2):
    Budget K (tri (n-d)) (fun u=>sees P k d (f u)→sees P (k+1) n (f u)):=by
  refine (slope f P k d n).map ?_
  intro u hs hu
  obtain ⟨A,e⟩:=sq u
  rw [sees,order_iff] at hu ⊢
  intro i
  rw [chartStep,X_pow_dvd_iff]
  intro j hj
  rw [coeff_X_pow_mul']
  split_ifs with h
  · by_cases lo:j-i<2*d
    · exact X_pow_dvd_iff.mp (hu i) _ lo
    have r:chart P k (f u)=chart P k A^2:=by rw [e,chartPow]
    rcases Nat.even_or_odd i with ⟨a,ha⟩|hi
    · rcases Nat.even_or_odd (j-i) with ⟨b,hb⟩|hb
      · have v:=hs a (Finset.mem_range.mpr (by omega)) (⟨b-d,by omega⟩:Fin (n-d-a))
        change ((chart P k (f u)).coeff (2*a)).coeff (2*(b-d+d))=0 at v
        rw [show i=2*a by omega,show j-2*a=2*(b-d+d) by omega]
        exact v
      rw [r,zeroOddX _ _ _ hb]
    rw [r,zeroOdd _ _ hi,coeff_zero]
  · rfl
end
section
variable {P:K[X]} {i j k l n:ℕ}
omit [CharP K 2] in
theorem order.zero (P:K[X]) (k:ℕ) (A:BiPoly K):order P k 0 A:=by
  rw [order,pow_zero,map_one];exact one_dvd _
omit [CharP K 2] in
theorem order.weaken (a:order P k n A) (e:i≤ n):order P k i A:=by
  rw [order,map_pow] at a ⊢
  exact (pow_dvd_pow _ e).trans a
omit [CharP K 2] in
theorem order.add (a:order P k n A) (b:order P k n B):order P k n (A+B):=by
  rw [order,map_add];exact dvd_add a b
omit [CharP K 2] in
theorem order.mul (a:order P k i A) (b:order P k j B):order P k (i+j) (A*B):=by
  rw [order,chartMul,pow_add,map_mul]
  exact mul_dvd_mul a b
omit [CharP K 2] in
theorem order.pow (a:order P k i A) (j:ℕ):order P k (i*j) (A^j):=by
  rw [order,chartPow,pow_mul,map_pow]
  exact pow_dvd_pow_of_dvd a _
omit [CharP K 2] in
theorem sees.weaken (a:sees P k n A) (e:i≤ n):sees P k i A:=
  order.weaken a (by omega)
omit [CharP K 2] in
theorem sees.add (a:sees P k n A) (b:sees P k n B):sees P k n (A+B):=
  order.add a b
omit [CharP K 2] in
theorem sees.mul (a:sees P k i A) (b:sees P k j B):sees P k (i+j) (A*B):=by
  rw [sees,mul_add];exact order.mul a b
omit [CharP K 2] in
theorem sees.pow (a:sees P k i A) (j:ℕ):sees P k (i*j) (A^j):=by
  rw [sees,←mul_assoc];exact order.pow a _
omit [CharP K 2] in
theorem sees.move (a:sees P k i A) {Q:K[X]} (e:X^k∣Q-P):sees Q k i A:=
  rebase P Q k _ A e a
abbrev lane (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
   M→ₗ[K] BiPoly K
abbrev Box (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
   Fin 4→Fin 2→lane K M
def scale (A:BiPoly K) (q:lane K M):lane K M where
  toFun:=fun u=>A*q u
  map_add':=by intro u v;rw [map_add,mul_add]
  map_smul':=by
    intro a u
    rw [map_smul,mulScalar,RingHom.id_apply,mulScalar,mul_left_comm]
def square (q:lane K M):= ∀u:M,∃A:BiPoly K,q u=A^2
omit [FiniteDimensional K M] in
theorem square.add {q t:lane K M} (h:square q) (e:square t):square (q+t):=by
  intro u
  obtain ⟨A,a⟩:=h u
  obtain ⟨B,b⟩:=e u
  exact ⟨A+B,by rw [LinearMap.add_apply,a,b,CharTwo.add_sq]⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem square.scale {q:lane K M} (h:square q) (e:∃W:BiPoly K,A=W^2):
    square (Grove.scale A q):=by
  intro u
  obtain ⟨B,b⟩:=h u
  obtain ⟨W,rfl⟩:=e
  exact ⟨W*B,by change W^2*q u=_;rw [b,mul_pow]⟩
end
section
def second (F:Box K M) (W:BiPoly K):Box K M:=
  fun i=> ![F i 0+scale W (F i 1),F i 1]
def first (F:Box K M) (G:BiPoly K):Box K M:=
  fun i j=> ![F 0 j+scale G (F 1 j)+scale (G^2) (F 2 j)+scale (G^3) (F 3 j),
    F 1 j+scale (G^2) (F 3 j),F 2 j+scale G (F 3 j),F 3 j] i
def center (F:Box K M) (G W:BiPoly K):=first (second F W) G
def smooth (F:Box K M):= ∀i j,square (F i j)
variable {F:Box K M}
omit [FiniteDimensional K M] in
theorem smooth.second (a:smooth F) (e:∃W:BiPoly K,A=W^2):smooth (Grove.second F A):=by
  intro i j
  fin_cases j
  · exact (a i 0).add ((a i 1).scale e)
  exact a i 1
omit [CharP K 2] in
theorem more (e:∃W:BiPoly K,A=W^2) (j:ℕ): ∃W:BiPoly K,A^j=W^2:=by
  obtain ⟨W,rfl⟩:=e
  exact ⟨W^j,by rw [←pow_mul,←pow_mul,mul_comm]⟩
omit [FiniteDimensional K M] in
theorem smooth.first (a:smooth F) (e:∃W:BiPoly K,A=W^2):smooth (Grove.first F A):=by
  intro i j
  fin_cases i
  · exact (((a 0 j).add ((a 1 j).scale e)).add ((a 2 j).scale (more e 2))).add
      ((a 3 j).scale (more e 3))
  · exact (a 1 j).add ((a 3 j).scale (more e 2))
  · exact (a 2 j).add ((a 3 j).scale e)
  exact a 3 j
omit [FiniteDimensional K M] in
theorem smooth.center (a:smooth F) (e:∃W:BiPoly K,A=W^2) (f:∃W:BiPoly K,B=W^2):
    smooth (Grove.center F A B):=(a.second f).first e
omit [CharP K 2] [FiniteDimensional K M] in
theorem scale_apply (A:BiPoly K) (f:lane K M) (u:M):scale A f u=A*f u:=rfl
omit [FiniteDimensional K M] in
theorem twiceFirst (F:Box K M) (A B:BiPoly K):
    first (first F A) B=first F (A+B):=by
  funext i j
  ext1 u
  fin_cases i <;> simp [first,scale_apply,CharTwo.add_sq]
  · rw [show (A+B)^3=(A+B)*(A^2+B^2) by rw [←CharTwo.add_sq];ring]
    ring
  all_goals ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem twiceSecond (F:Box K M) (A B:BiPoly K):
    second (second F A) B=second F (A+B):=by
  funext i j
  ext1 u
  fin_cases j <;> simp [second,scale_apply]
  ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem change (F:Box K M) (G W:BiPoly K):
    second (first F G) W=first (second F W) G:=by
  funext i j
  ext1 u
  fin_cases i <;> fin_cases j <;> simp [first,second,scale_apply] <;> ring
omit [FiniteDimensional K M] in
theorem recenter (F:Box K M) (G W G' W':BiPoly K):
    center (center F G W) (G+G') (W+W')=center F G' W':=by
  rw [center,center,change,twiceFirst,twiceSecond,←add_assoc,←add_assoc,
    CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add,zero_add]
  rfl
end
section
def need (m t r:ℕ) (i:Fin 4) (j:Fin 2):=m-(i.val*t+j.val*r)
def target (F:Box K M) (P:K[X]) (k m t r:ℕ) (u:M):=
  ∀i j,sees P k (need m t r i j) (F i j u)
variable {F:Box K M} {P Q:K[X]} {u:M} {k m t r:ℕ}
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.changed (a:target F P k m t r u) (e:X^k∣Q-P):target F Q k m t r u:=
  fun i j=>(a i j).move e
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.second (a:target F P k m t r u) (e:sees P k r A):
    target (Grove.second F A) P k m t r u:=by
  intro i j
  fin_cases j
  · exact (a i 0).add ((e.mul (a i 1)).weaken (by simp [need];omega))
  exact a i 1
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.first (a:target F P k m t r u) (e:sees P k t A):
    target (Grove.first F A) P k m t r u:=by
  intro i j
  fin_cases i
  · exact (((a 0 j).add ((e.mul (a 1 j)).weaken (by simp [need];omega))).add
      (((e.pow 2).mul (a 2 j)).weaken (by simp [need];omega))).add
      (((e.pow 3).mul (a 3 j)).weaken (by simp [need];omega))
  · exact (a 1 j).add (((e.pow 2).mul (a 3 j)).weaken (by simp [need];omega))
  · exact (a 2 j).add ((e.mul (a 3 j)).weaken (by simp [need];omega))
  exact a 3 j
omit [FiniteDimensional K M] in
theorem target.chart (G W G' W':BiPoly K) (a:target (center F G W) P k m t r u)
    (e:X^k∣Q-P) (d:sees Q k t (G+G')) (f:sees Q k r (W+W')):
    target (center F G' W') Q k m t r u:=by
  rw [←recenter F G W G' W']
  exact ((a.changed e).second f).first d
def fee (m t r m' t' r':ℕ):=
  ∑i:Fin 4,∑j:Fin 2,tri (need m' t' r' i j-need m t r i j)
theorem increment (F:Box K M) (sm:smooth F) (P:K[X]) (k m t r m' t' r':ℕ):
    Budget K (fee m t r m' t' r') (fun u=>
      target F P k m t r u→ target F P (k+1) m' t' r' u):=by
  let c (i:Fin 4) (j:Fin 2):=tri (need m' t' r' i j-need m t r i j)
  let a (i:Fin 4) (j:Fin 2) (u:M):=
    sees P k (need m t r i j) (F i j u)→sees P (k+1) (need m' t' r' i j) (F i j u)
  have pay (i:Fin 4) (j:Fin 2):Budget K (c i j) (a i j):=
    descent (F i j) P k _ _ (sm i j)
  have b (i:Fin 4):=Budget.all (n:=c i) (p:=a i) Finset.univ (fun j _=>pay i j)
  have d:=Budget.all (n:=fun i=>∑j,c i j) (p:=fun i u=>∀j∈Finset.univ,a i j u)
    Finset.univ (fun i _=>b i)
  exact d.map (fun u hu v i j=>hu i (Finset.mem_univ _) j (Finset.mem_univ _) (v i j))
end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
structure Stamp (K:Type) [Field K] where
  P:K[X]
  depth:ℕ
  mass:ℕ
  t:ℕ
  r:ℕ
  G:BiPoly K
  W:BiPoly K
namespace Stamp
variable (p q:Stamp K)
def charge:=fee p.mass p.t p.r q.mass q.t q.r
def wants (F:Box K M) (u:M):=target (center F p.G p.W) p.P p.depth p.mass p.t p.r u
structure link:Prop where
  step:q.depth=p.depth+1
  share:X^p.depth∣q.P-p.P
  dg:sees q.P p.depth p.t (p.G+q.G)
  dw:sees q.P p.depth p.r (p.W+q.W)
  sg: ∃A:BiPoly K,q.G=A^2
  sw: ∃A:BiPoly K,q.W=A^2
omit [CharP K 2] [FiniteDimensional K M] in
theorem origin (a:p.mass=0) (F:Box K M) (u:M):p.wants F u:=by
  intro i j
  rw [sees,need,a,Nat.zero_sub,mul_zero]
  exact order.zero _ _ _
theorem single (a:p.link q) (F:Box K M) (sm:smooth F):
    Budget K (p.charge q) (fun u=>p.wants F u→ q.wants F u):=by
  refine (increment (center F q.G q.W) (sm.center a.sg a.sw)
    q.P p.depth p.mass p.t p.r q.mass q.t q.r).map ?_
  intro u hu v
  rw [wants,a.step]
  exact hu (target.chart _ _ _ _ v a.share a.dg a.dw)
end Stamp
theorem forest {I:Type} (s:Finset I) (p q:I→ Stamp K) (F:Box K M) (sm:smooth F)
    (link:∀i∈s,(p i).link (q i))
    (prev:∀i∈s,(p i).mass=0 ∨ ∃j∈s,q j=p i):
    Budget K (∑i∈s,(p i).charge (q i)) (fun u=>∀i∈s,(q i).wants F u):=by
  refine (Budget.all (p:=fun i u=>(p i).wants F u→(q i).wants F u)
    s (fun i hi=>(p i).single (q i) (link i hi) F sm)).map ?_
  intro u hu
  have recGoal (n:ℕ): ∀i∈s,(q i).depth≤ n→(q i).wants F u:=by
    induction n with
    | zero=>
      intro i hi le
      have:=(link i hi).step
      omega
    | succ n ih=>
      intro i hi le
      apply hu i hi
      rcases prev i hi with a|⟨j,hj,e⟩
      · exact (p i).origin a F u
      rw [←e]
      have:=(link i hi).step
      exact ih j hj (by rw [e];omega)
  exact fun i hi=>recGoal _ i hi le_rfl
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 250000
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
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
def high (k:ℕ) (u:FractionRing K[X]):=
  ∃a b:K[X],b.eval 0≠0∧φ b*u=φ (X^k*a)
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem basic (p:K[X]):high 0 (φ p):=by
  refine ⟨p,1,by simp,?_⟩
  rw [map_one,one_mul,pow_zero,one_mul]
omit [CharP K 2] in
theorem vanish (k:ℕ):high k (0:FractionRing K[X]):=by
  exact ⟨0,1,by simp,by simp⟩
omit [CharP K 2] in
theorem axis (k:ℕ):high k (φ (X^k)):=by
  exact ⟨1,1,by simp,by simp⟩
omit [CharP K 2] in
theorem down (h:high i u) (e:j≤ i):high j u:=by
  obtain ⟨a,b,bn,v⟩:=h
  exact ⟨X^(i-j)*a,b,bn,by rw [v,←mul_assoc,←pow_add,Nat.add_sub_of_le e]⟩
omit [CharP K 2] in
theorem add (h:high i u) (l:high i v):high i (u+v):=by
  obtain ⟨a,b,bn,x⟩:=h
  obtain ⟨c,e,en,y⟩:=l
  refine ⟨e*a+b*c,b*e,by rw [eval_mul];exact mul_ne_zero bn en,?_⟩
  rw [map_mul,mul_add,mul_right_comm,x,mul_assoc _ _ v,y,←map_mul,←map_mul,←map_add]
  congr 1
  ring
omit [CharP K 2] in
theorem mul (h:high i u) (l:high j v):high (i+j) (u*v):=by
  obtain ⟨a,b,bn,x⟩:=h
  obtain ⟨c,e,en,y⟩:=l
  refine ⟨a*c,b*e,by rw [eval_mul];exact mul_ne_zero bn en,?_⟩
  rw [map_mul,mul_mul_mul_comm,x,y,←map_mul,pow_add,mul_mul_mul_comm]
omit [CharP K 2] in
theorem pow (h:high i u) (j:ℕ):high (i*j) (u^j):=by
  obtain ⟨a,b,bn,x⟩:=h
  exact ⟨a^j,b^j,by rw [eval_pow];exact pow_ne_zero _ bn,
    by rw [map_pow,←mul_pow,x,←map_pow,mul_pow,←pow_mul]⟩
end high
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
variable {h f:BiPoly K} (p:Plane51 h f)
include p N in
theorem r_ev (y:E) (dy:V(y) f=V(y) h*d.d1 y):
    d.d1 (φ X*V(y) h*y)=V(y) (R51 h f):=by
  rw [d.m1,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,(chain N y h).1,p.hy,map_zero]
  simp only [R51,map_add,map_mul,evC,evX,dy]
  ring
include p N in
theorem w_ev (y:E) (dy:V(y) f=V(y) h*d.d1 y):
    d.d2 (V(y) h^2*V(y) (R51 h f))=value51 h f d y:=by
  rw [d.m2,d.sq2,d.sq1,zero_mul,add_zero,(chain N y h).1,p.hy,map_zero,mul_zero,
    add_zero,evSecond N p y dy]
def rP (a b H:K[X]):=(X *H*b*a).derivative
def wP (a b H:K[X]):=hasseDeriv 2 (b^2*H^2*rP a b H)
include p N in
theorem clear_r (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
    (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h):
    φ r^4*φ (rP a b H)=φ b^6*V(y) (R51 h f):=by
  have eq:φ r^4*φ (X*H*b*a)=φ b^6*(φ X*V(y) h*y):=by
    simp only [map_mul,yn]
    linear_combination φ X*φ b^2*y*hh
  have e:=congrArg d.d1 eq
  rw [d.m1,(d.pow4 _).1,zero_mul,add_zero,N.map1,hasseDeriv_one,d.m1,
      show (φ b)^6=((φ b)^3)^2 by ring,d.sq1,zero_mul,add_zero,r_ev N p y dy] at e
  rw [show (φ b)^6=((φ b)^3)^2 by ring]
  exact e
include p N in
theorem clear_w (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
    (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h):
    φ r^12*φ (wP a b H)=φ b^16*value51 h f d y:=by
  have er:=clear_r N p a b r H y dy yn hh
  have eq:φ r^12*φ (b^2*H^2*rP a b H)=φ b^16*(V(y) h^2*V(y) (R51 h f)):=by
    simp only [map_mul,map_pow]
    calc
      _=φ b^2*(φ r^4*φ H)^2*(φ r^4*φ (rP a b H)):=by ring
      _=_:=by rw [hh,er];ring
  have e:=congrArg d.d2 eq
  rw [show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring,
      d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,N.map2,d.m2,
      (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,w_ev N p y dy] at e
  rw [show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring]
  exact e
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
namespace Move51
omit [CharP K 2] in
theorem mulScalar (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
def turn (r μ:K[X]) (n w:ℕ):BiPoly K→ₗ[K] BiPoly K where
 toFun:=fun A=> ∑l∈Finset.range (n+1),C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
 map_add':=by intro A B;simp [add_mul,Finset.sum_add_distrib]
 map_smul':=by
   intro a A
   rw [RingHom.id_apply,mulScalar,mulScalar,Finset.mul_sum]
   simp only [coeff_C_mul,map_mul,mul_assoc]
variable (r μ:K[X]) (n w:ℕ) (A:BiPoly K)
omit [CharP K 2] in
theorem turn_deg:(turn r μ n w A).natDegree≤2*n:=by
  apply natDegree_sum_le_of_forall_le
  intro l hl
  have eq:=Finset.mem_range.mp hl
  rw [← map_mul]
  refine (natDegree_C_mul_le _ _).trans ?_
  simp only [natDegree_pow,natDegree_X_add_C,mul_one]
  omega
theorem turn_flat (xd:dXBi A=0):
    dXBi (turn r μ n w A)=0∧(turn r μ n w A).derivative=0:=by
  let p:=fun l:ℕ=> C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
  suffices hh:∀ s:Finset ℕ,dXBi (∑ l∈s,p l)=0∧derivative (∑ l∈s,p l)=0 from hh _
  intro s
  induction s using Finset.induction_on with
  | empty=> simp [dxzero]
  | @insert l s hl ih=>
    have hy:=congrArg (·.coeff (2*l)) xd
    rw [coeff_dXBi,coeff_zero] at hy
    rw [Finset.sum_insert hl,dXBi_add,derivative_add,ih.1,ih.2]
    simp only [p,pow_mul',map_pow,dXBi_mul,dxC,hy,map_zero,sqdx,derivative_mul,
       derivative_C,sqdy,zero_mul,mul_zero,add_zero,and_self]
theorem turn_inj (rn:r≠0) (ad:A.natDegree≤2*n) (yd:A.derivative=0)
    (zero:turn r μ n w A=0):A=0:=by
  have zz:(∑ l∈ Finset.range (n+1),C (A.coeff (2*l)*r^(2*(w-l)))*X^(2*l))=0:=by
    have e:=congrArg (taylor μ) zero
    simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_zero,taylor_mul,taylor_pow,
      map_add,taylor_X,taylor_C,add_assoc,CharTwo.add_self_eq_zero,add_zero,←map_mul] at e
    exact e
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_cases pn:i%2=0
  · obtain ⟨l,rfl⟩: ∃l,i=2*l:=⟨i/2,by omega⟩
    by_cases xl:l≤ n
    · have h:=congrArg (·.coeff (2*l)) zz
      rw [finsetSum_coeff,Finset.sum_eq_single l,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at h
      · exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ rn)
      · intro j _ hj
        rw [coeff_C_mul_X_pow,if_neg (by omega)]
      · intro hn;exact (hn (Finset.mem_range.mpr (by omega))).elim
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have h:=congrArg (·.coeff (i-1)) yd
    rw [coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
        show i%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
    exact h
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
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
namespace Move51
local notation "V("y")" => eval₂RingHom φ y
structure Travel51 (d:Hasse E) (h f:BiPoly K) (r μ b:K[X]) (y:E) (D ws R W:ℕ) where
  a:K[X]
  e:K[X]
  g:K[X]
  bd:b.natDegree≤ D
  ad:a.natDegree≤ ws-D
  ed:e.natDegree≤ R+D
  gd:g.natDegree≤ W+3*D
  ae:φ r*φ a=φ b*(y+φ μ)
  er:φ r^4*φ e=φ b^6*V(y) (R51 h f)
  gw:φ r^12*φ g=φ b^16*value51 h f d y
variable {h f:BiPoly K} {r μ b:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
variable (u:Travel51 d h f r μ b y D ws R W)
def price (D ws R W n M j k L:ℕ) (A:BiPoly K):Prop:=
  n+3*k+8*j≤ M ∧ ∀ l≤ n,A.coeff (2*l)≠0 →
    (A.coeff (2*l)).natDegree+2*l*(ws-D)+2*(M-l-3*k-8*j)*D+k*(R+D)+j*(W+3*D)≤2*L+12*D
include u in
theorem Travel51.clearWithFactor (n M j k L i:ℕ) (A:BiPoly K) (hi:i≤ j)
    (room:i*(W+3*D)≤2*L+12*D) (pay:price D ws R W n M j k L A):
    ∀ (t:K[X]) (v:ℕ), t∣b →
    (∀ l≤n,t^(2*(v-(M-l-3*k-8*j)))∣A.coeff (2*l)) →
    ∃ G:K[X],t^(2*v)∣G ∧ G.natDegree+i*(W+3*D)≤2*L+12*D ∧
     φ G*(φ r)^(2*(M-6*i))=(φ b)^(2*(M-8*i))*V(y) (turn r μ n (M-6*j-2*k) A) *
        V(y) (R51 h f)^k*(value51 h f d y)^(j-i):=by
  intro t v tb cols
  let T:=fun l:ℕ=> A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))*u.e^k*u.g^(j-i)
  refine ⟨∑ l∈Finset.range (n+1),T l,?_,?_,?_⟩
  · apply Finset.dvd_sum
    intro l hl
    have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    let a:=M-l-3*k-8*j
    have bd:t^(2*a)∣b^(2*a):=pow_dvd_pow_of_dvd tb _
    have col:=dvd_mul_of_dvd_left (cols l le) (u.a^(2*l))
    have dvd:=mul_dvd_mul col bd
    rw [←pow_add] at dvd
    have e:2*v≤2*(v-a)+2*a:=by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((pow_dvd_pow _ e).trans dvd) _) _
  · rw [←Nat.le_sub_iff_add_le room]
    apply natDegree_sum_le_of_forall_le
    intro l hl
    have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    by_cases hn:A.coeff (2*l)=0
    · simp [T,hn]
    have p:=pay.2 l le hn
    rw [Nat.le_sub_iff_add_le room]
    unfold T
    have r1:=Nat.mul_le_mul_left (2*l) u.ad
    have r2:=Nat.mul_le_mul_left (2*(M-l-3*k-8*j)) u.bd
    have r3:=Nat.mul_le_mul_left k u.ed
    have r4:=Nat.mul_le_mul_left (j-i) u.gd
    have r5:(j-i)*(W+3*D)+i*(W+3*D)=j*(W+3*D):=by rw [←add_mul,Nat.sub_add_cancel hi]
    have m1:=natDegree_mul_le (p:=A.coeff (2*l)) (q:=u.a^(2*l))
    have m2:=natDegree_mul_le (p:=A.coeff (2*l)*u.a^(2*l)) (q:=b^(2*(M-l-3*k-8*j)))
    have m3:=natDegree_mul_le (p:=A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))) (q:=u.e^k)
    have m4:=natDegree_mul_le (p:=A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))*u.e^k) (q:=u.g^(j-i))
    rw [natDegree_pow] at m1 m2 m3 m4
    omega
  · simp only [map_sum,Finset.sum_mul,T,map_mul,map_pow,turn,LinearMap.coe_mk,AddHom.coe_mk,
      Finset.mul_sum,map_add,evX,evC]
    apply Finset.sum_congr rfl
    intro l hl
    have m:=pay.1
    have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have rdot:2*(M-6*i)=2*l+4*k+12*(j-i)+2*(M-6*j-2*k-l):=by omega
    have bdot:2*(M-8*i)=2*l+6*k+16*(j-i)+2*(M-l-3*k-8*j):=by omega
    rw [rdot,bdot]
    simp only [pow_add]
    calc
      _=φ (A.coeff (2*l))*(φ r)^(2*(M-6*j-2*k-l))*(φ b)^(2*(M-l-3*k-8*j)) *
           (φ r*φ u.a)^(2*l)*((φ r)^4*φ u.e)^k*((φ r)^12*φ u.g)^(j-i):=by
         simp only [mul_pow,←pow_mul];ring
      _=_:=by
        have eee:=Travel51.er u
        have eww:=Travel51.gw u
        have eqq:=u.ae
        rw [eqq,eee,eww]
        simp only [mul_pow,←pow_mul]
        ring
include u in
theorem Travel51.clear (n M j k L i:ℕ) (A:BiPoly K) (hi:i≤ j)
    (room:i*(W+3*D)≤2*L+12*D) (pay:price D ws R W n M j k L A):
    ∃ G:K[X],G.natDegree+i*(W+3*D)≤2*L+12*D ∧
     φ G*(φ r)^(2*(M-6*i))=(φ b)^(2*(M-8*i))*V(y) (turn r μ n (M-6*j-2*k) A) *
        V(y) (R51 h f)^k*(value51 h f d y)^(j-i):=by
  obtain ⟨G,_,gd,ge⟩:=u.clearWithFactor n M j k L i A hi room pay 1 0
      (one_dvd _) (by intros;simp)
  exact ⟨G,gd,ge⟩
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
namespace Move51
structure Layout where
  D:ℕ
  ws:ℕ
  R:ℕ
  W:ℕ
  M:ℕ
  L:ℕ
  n:Fin 4→Fin 2→ℕ
  P:Fin 4→Fin 2→ℕ
  wide:2*D≤ ws
  room:3*(W+3*D)≤2*L+12*D
  den: ∀j k,n j k+3*k.val+8*j.val≤ M
  fit: ∀j k,n j k*(ws-2*D)≤ P j k
  pay: ∀j k,2*P j k+2*M*D+j.val*W+k.val*R ≤
        2*L+12*D+(13*j.val+5*k.val)*D
namespace Layout
variable (b:Layout)
abbrev space (K:Type):=(j:Fin 4)→(k:Fin 2)→
  (l:Fin (b.n j k+1))→ Fin (b.P j k+1-l.val*(b.ws-2*b.D))→ K
private theorem total {n D p:ℕ} (h:n*D≤ p):
    (∑ l:Fin (n+1),(p+1-l.val*D))=(n+1)*(p+1)-((n+1)*n/2)*D:=by
  have eq:(∑ l:Fin (n+1),(p+1-l.val*D)) + ∑ l:Fin (n+1),l.val*D=(n+1)*(p+1):=by
    have c:(n+1)*(p+1)=∑ _l:Fin (n+1),(p+1):=by simp
    rw [←Finset.sum_add_distrib,c]
    apply Finset.sum_congr rfl
    intro l hl
    exact Nat.sub_add_cancel ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ l.isLt)).trans (Nat.le_succ_of_le h))
  rw [←Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun l:ℕ=>l),Finset.sum_range_id,Nat.add_sub_cancel] at eq
  omega
def count:= ∑ j,∑ k,((b.n j k+1)*(b.P j k+1)-((b.n j k+1)*b.n j k/2)*(b.ws-2*b.D))
omit [CharP K 2] in
theorem dim:Module.finrank K (b.space K)=b.count:=by
  unfold space count
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Fintype.card_fin]
  exact total (b.fit j k)
end Layout
section
variable {R:Type} [CommRing R] {n:ℕ}
def stream (a:Fin n→ R):R[X]:= ∑i,C (a i)*X^(2*i.val)
theorem stream_coeff (a:Fin n→ R) (i:Fin n):(stream a).coeff (2*i.val)=a i:=by
  rw [stream,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      coeff_C_mul_X_pow,if_pos rfl]
  intro j _ hj
  rw [coeff_C_mul_X_pow,if_neg (by omega)]
theorem stream_deg (a:Fin n→ R):(stream a).natDegree≤2*(n-1):=by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
theorem stream_add (a b:Fin n→ R):
    stream (fun i=>a i+b i)=stream a+stream b:=by
  simp only [stream,map_add,add_mul,Finset.sum_add_distrib]
theorem stream_mul (c:R) (a:Fin n→ R):
    stream (fun i=>c*a i)=C c*stream a:=by
  simp only [stream,map_mul,Finset.mul_sum,mul_assoc]
theorem stream_flat [CharP R 2] (a:Fin n→ R):(stream a).derivative=0:=by
  rw [stream,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have s (p:R[X]):(p^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm _ p]
    exact CharTwo.add_self_eq_zero _
  rw [pow_mul',derivative_mul,derivative_C,s,zero_mul,mul_zero,add_zero]
end
namespace Layout
variable (b:Layout)
def base (j:Fin 4) (k:Fin 2):b.space K→ₗ[K] BiPoly K where
  toFun:=fun u=> stream fun l=>stream (u j k l)
  map_add':=by
    intro u v
    change stream (fun l=>stream (fun i=>u j k l i+v j k l i))=_
    simp only [stream_add]
  map_smul':=by
    intro c u
    rw [RingHom.id_apply,Move51.mulScalar]
    change stream (fun l=>stream (fun i=>c*u j k l i))=_
    simp only [stream_mul]
variable (j:Fin 4) (k:Fin 2) (u:b.space K)
theorem base_deg:(b.base j k u).natDegree≤2*b.n j k:=by
  exact stream_deg _
theorem base_dx:dXBi (b.base j k u)=0:=by
  let A:=fun l=>C (stream (u j k l))*X^(2*l.val)
  suffices hh:∀s,dXBi (∑ l∈s,A l)=0 from hh _
  intro s
  induction s using Finset.induction_on with
  | empty=> simp [dxzero]
  | @insert l s hl ih=>
    rw [Finset.sum_insert hl,dXBi_add,ih,add_zero]
    unfold A
    rw [dXBi_mul,dxC,stream_flat,map_zero,pow_mul',sqdx,zero_mul,mul_zero,add_zero]
theorem base_price:price b.D b.ws b.R b.W (b.n j k) b.M j.val k.val b.L (b.base j k u):=by
  refine ⟨b.den _ _,?_⟩
  intro l hl _
  let a:Fin (b.n j k+1):=⟨l,Nat.lt_succ_of_le hl⟩
  have eq:(b.base j k u).coeff (2*l)=stream (u j k a):=stream_coeff _ a
  rw [eq]
  have deg:=(stream_deg (u j k a))
  have p:=b.pay j k
  have nx:=b.den j k
  have hi:=b.fit j k
  have hd:=Nat.mul_le_mul_right (b.ws-2*b.D) hl
  have m:=b.wide
  change _≤2*(b.P j k+1-l*(b.ws-2*b.D)-1) at deg
  rw [Nat.sub_sub,Nat.add_sub_add_right] at deg
  have s1:l≤ b.M:=by omega
  have s2:3*k.val≤ b.M-l:=by omega
  have s3:8*j.val≤ b.M-l-3*k.val:=by omega
  have s4:b.D≤ b.ws:=by omega
  zify [hd.trans hi,m,s4,s1,s2,s3] at deg p ⊢
  linear_combination deg+p
def pol (b:Layout) (r μ:K[X]) (j:Fin 4) (k:Fin 2):b.space K→ₗ[K] BiPoly K:=
  (turn r μ (b.n j k) (b.M-6*j.val-2*k.val)).comp (b.base j k)
theorem clean (b:Layout) (r μ:K[X]) (j:Fin 4) (k:Fin 2) (u:b.space K):
    dXBi (b.pol r μ j k u)=0∧(b.pol r μ j k u).derivative=0:=
  turn_flat _ _ _ _ _ (b.base_dx _ _ _)
theorem deg (b:Layout) (r μ:K[X]) (j:Fin 4) (k:Fin 2) (u:b.space K):
    (b.pol r μ j k u).natDegree≤2*b.n j k:=
  turn_deg _ _ _ _ _
theorem inject (b:Layout) (r μ:K[X]) (rn:r≠0) (j:Fin 4) (k:Fin 2) (u:b.space K)
    (zero:b.pol r μ j k u=0):u j k=0:=by
  have h:=turn_inj r μ _ _ _ rn (b.base_deg j k u) (stream_flat _) zero
  funext l i
  have v:stream (u j k l)=0:=by
    have e:(b.base j k u).coeff (2*l.val)=stream (u j k l):=stream_coeff _ l
    rw [h,coeff_zero] at e
    exact e.symm
  have e:=stream_coeff (u j k l) i
  rw [v,coeff_zero] at e
  exact e.symm
def combined (b:Layout) (h f:BiPoly K) (r μ:K[X]) (j:Fin 4):
    b.space K→ₗ[K] BiPoly K where
  toFun:=fun u=>b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u
  map_add':=by intro a d;rw [map_add,map_add,mul_add];ring
  map_smul':=by
    intro a u
    rw [RingHom.id_apply,map_smul,map_smul,Move51.mulScalar,Move51.mulScalar,Move51.mulScalar];ring
def family (b:Layout) (h f:BiPoly K) (r μ:K[X]):Four K (b.space K):=
  ⟨b.combined h f r μ 3,b.combined h f r μ 2,b.combined h f r μ 1,b.combined h f r μ 0⟩
end Layout
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
