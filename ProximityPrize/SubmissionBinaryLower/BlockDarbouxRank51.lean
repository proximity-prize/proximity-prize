import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
import ProximityPrize.SubmissionBinaryLower.JetComplete
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
section

omit [CharP K 2] in
theorem sep {c : Finset E} {A : BiPoly K} (big : A.natDegree< c.card)
    (all : ∀ y∈c,eval₂RingHom φ y A=0) : A=0 := by
  by_contra n
  have nz : A.map φ≠0 := by
    intro e
    exact n ((Polynomial.map_injective φ (IsFractionRing.injective K[X] E)) (by simpa using e))
  have sub : c⊆(A.map φ).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset,mem_roots nz]
    change (A.map φ).eval y=0
    rw [←eval₂_eq_eval_map]
    exact all y hy
  exact big.not_ge ((Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)))

include N in
theorem iter (y : E) : d.d1 (d.d1 y)=0 ∧ d.d2 (d.d2 y)=0 ∧
    d.d1 (d.d2 y)=d.d2 (d.d1 y) := by
  obtain ⟨p,q,hq,ey⟩:=IsFractionRing.div_surjective K[X] y
  have qn : φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero hq)
  have e : (φ q)^4*y=φ (q^3*p) := by
    rw [←ey,map_mul,map_pow]
    field_simp
  have a : ∀ x : E, d.d1 ((φ q)^4*x)=(φ q)^4*d.d1 x := by
    intro x; rw [d.m1,(d.pow4 _).1,zero_mul,add_zero]
  have b : ∀ x : E, d.d2 ((φ q)^4*x)=(φ q)^4*d.d2 x := by
    intro x; rw [d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero]
  have dn (P : K[X]) : P.derivative.derivative=0 := by
    ext n
    rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
    rcases (show (n+1)%2=0 ∨ (n+1+1)%2=0 by omega) with f|f
    · rw [CharTwo.natCast_eq_mod (n+1),f,Nat.cast_zero,mul_zero]
    · rw [CharTwo.natCast_eq_mod (n+1+1),f,Nat.cast_zero,mul_zero,zero_mul]
  have mul {x y:E} : (φ q)^4*x=(φ q)^4*y → x=y:=mul_left_cancel₀ (pow_ne_zero 4 qn)
  refine ⟨mul ?_,mul ?_,mul ?_⟩
  · rw [←a,←a,e,N.map1,N.map1,hasseDeriv_one,dn,map_zero,mul_zero]
  · rw [←b,←b,e,N.map2,N.map2,yy2,map_zero,mul_zero]
  · rw [←a,←b,e,N.map2,N.map1,←b,←a,e,N.map1,N.map2,hasseDeriv_one,hcomm]

omit [CharP K 2] in
theorem dxC (a : K[X]) : dXBi (C a)=C a.derivative := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_dXBi,coeff_C,coeff_C]
  split <;> simp
omit [CharP K 2] in
theorem xxC (a : K[X]) : Hxx51 (C a)=C (hasseDeriv 2 a) := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_Hxx51,coeff_C,coeff_C]
  split <;> simp
omit [CharP K 2] in
theorem dxX : dXBi (X:BiPoly K)=0 := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_dXBi,coeff_X,coeff_zero]
  split <;> simp
omit [CharP K 2] in
theorem xxX : Hxx51 (X:BiPoly K)=0 := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_Hxx51,coeff_X,coeff_zero]
  split
  · simpa only [map_one] using (hasseDeriv_C 2 (1:K) (by decide))
  · exact map_zero _
omit [CharP K 2] in
theorem evC (y : E) (a : K[X]) : eval₂RingHom φ y (C a)=φ a := eval₂_C _ _
omit [CharP K 2] in
theorem evX (y : E) : eval₂RingHom φ y X=y := eval₂_X _ _

omit [CharP K 2] in
include N in
theorem chain (y : E) (A : BiPoly K) :
    let V := eval₂RingHom φ y
    d.d1 (V A)=V (dXBi A)+d.d1 y * V A.derivative ∧
    d.d2 (V A)=V (Hxx51 A)+d.d1 y *V (dXBi A.derivative)+
      d.d1 y ^2 * V (hasseDeriv 2 A)+d.d2 y * V A.derivative := by
  dsimp only
  induction A using Polynomial.induction_on with
  | C a =>
    simp only [dxC,xxC,evC,derivative_C,dxzero,hasseDeriv_C _ _ (by decide : 0<2),
      N.map1,N.map2,hasseDeriv_one,map_zero,mul_zero,add_zero,and_self]
  | add p q hp hq =>
    simp only [dXBi_add,map_add,xxadd,hp.1,hp.2,hq.1,hq.2]
    constructor <;> ring
  | monomial n a h =>
    rw [pow_succ,←mul_assoc]
    generalize hb : C a*X^n=P at h ⊢
    simp only [dXBi_mul,derivative_mul,dXBi_add,xxmul,hmul,dxX,xxX,
      derivative_X,hasseDeriv_X 2 (by decide),map_mul,map_add,
      evX,d.m1,d.m2,h.1,h.2,mul_zero,mul_one,add_zero]
    constructor <;> ring

end
section
variable {h f B g : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

omit [CharP K 2] in
include N in
theorem evD (y : E) (dy : V(y) f=V(y) h*d.d1 y) (A : BiPoly K) :
    V(y) (D51 h f A)=V(y) h*d.d1 (V(y) A) := by
  have t := (chain N y A).1
  unfold D51
  rw [map_add,map_mul,map_mul,dy,t]
  ring

omit [CharP K 2] in
include N in
theorem evJ (y : E) (dy : V(y) f=V(y) h*d.d1 y) (A : BiPoly K) :
    V(y) (J51 h f A)+V(y) h ^2*d.d2 y*V(y) A.derivative=V(y) h ^2*d.d2 (V(y) A) := by
  have t := (chain N y A).2
  unfold J51
  simp only [map_add,map_mul,map_pow,dy,t]
  ring

include N in
theorem evZ (hy:h.derivative=0) (fy:f.derivative=dXBi h)
    (y : E) (dy : V(y) f=V(y) h*d.d1 y) :
    let Z := V(y) h ^3*d.d2 y
    V(y) h*d.d1 Z=V(y) (μ51 h f) ∧
    V(y) h ^3*d.d2 Z=V(y) (J51 h f h)*Z+V(y) h*V(y) (dXBi h)*V(y) (μ51 h f) := by
  dsimp only
  have hn := (chain N y h).1
  rw [hy,map_zero,mul_zero,add_zero] at hn
  have jh := evJ N y dy h
  have jf := evJ N y dy f
  rw [hy,map_zero,mul_zero,add_zero] at jh
  obtain ⟨it,ii,ic⟩:=iter N y
  rw [fy,←hn,dy,d.m2,it,mul_zero,add_zero] at jf
  have z : V(y) h*d.d1 (V(y) h ^3*d.d2 y)=V(y) (μ51 h f) := by
    unfold μ51
    rw [map_add (V(y)),map_mul (V(y)),map_mul (V(y)),dy,jh,d.m1,d.cu1,ic]
    linear_combination -V(y) h*jf+
      (V(y) h^3*d.d1 (V(y) h)*d.d2 y-V(y) h^3*d.d1 y*d.d2 (V(y) h))*
      CharTwo.two_eq_zero (R:=E)
  refine ⟨z,?_⟩
  rw [←z,jh,←hn,d.m2,d.cu2,d.m1,d.cu1,ii,mul_zero,zero_add]
  ring

def dbErr (h f B g : BiPoly K) := D51 h f B + g^2 * μ51 h f
def fitErr (h f B g : BiPoly K) :=
    B * (B.derivative + g^2*J51 h f h + h*(D51 h f g)^2) +
    h*g^2 * (J51 h f B + dXBi h*g^2*μ51 h f)

include N in
theorem cancel (hy:h.derivative=0) (fy:f.derivative=dXBi h)
    (y : E) (dy : V(y) f=V(y) h*d.d1 y)
    (byT : V(y) B=V(y) g ^2 * (V(y) h ^3*d.d2 y)) :
    V(y) (dbErr h f B g)=0 ∧ V(y) (fitErr h f B g)=0 := by
  obtain ⟨z1,z2⟩:=evZ N hy fy y dy
  constructor
  · unfold dbErr
    rw [map_add,map_mul,map_pow,evD N y dy,byT,d.m1,d.sq1,zero_mul,add_zero,
      mul_left_comm,z1,CharTwo.add_self_eq_zero]
  · have j := evJ N y dy B
    rw [byT,d.m2,d.sq1,d.sq2,zero_mul,add_zero] at j
    unfold fitErr
    simp only [map_add,map_mul,map_pow,evD N y dy g,byT]
    linear_combination V(y) h*V(y) g^2*j+V(y) g^4*z2+
      (V(y) g^4*V(y) (J51 h f h)*(V(y) h^3*d.d2 y)+
       V(y) h*V(y) g^4*V(y) (dXBi h)*V(y) (μ51 h f)+
       V(y) h^4*V(y) g^2*d.d2 y*(V(y) h*d.d1 (V(y) g))^2)*
        CharTwo.two_eq_zero (R:=E)

include N in
theorem extract (hy:h.derivative=0) (fx:dXBi f=0) (fy:f.derivative=dXBi h)
    (hn : h≠0) (gn:g≠0) (rel : IsRelPrime B (h*g^2))
    (c : Finset E) (dbcap : (dbErr h f B g).natDegree< c.card)
    (fitcap : (fitErr h f B g).natDegree< c.card)
    (dy : ∀y∈c,V(y) f=V(y) h*d.d1 y)
    (byT : ∀y∈c,V(y) B=V(y) g ^2 * (V(y) h ^3*d.d2 y)) :
    Jet51 h f B g := by
  have fit (y:E) (hyc:y∈c) := cancel N hy fy y (dy y hyc) (byT y hyc)
  have e := sep dbcap (fun y hyc => (fit y hyc).1)
  unfold dbErr at e
  refine old hn gn hy fx fy rel ?_ (sep fitcap (fun y hyc => (fit y hyc).2))
  linear_combination e - g^2 * μ51 h f * CharTwo.two_eq_zero (R:=BiPoly K)

end
section
variable {h f A B g : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

def diffL (h f A B : BiPoly K) :=
  A * D51 h f B - B * D51 h f A - A^2 * μ51 h f
def tailL (h f A B : BiPoly K) :=
  A^2*dXBi h*μ51 h f + A*D51 h f A*μ51 h f + B*J51 h f A - A*J51 h f B
def hasseL (h f A B : BiPoly K) :=
  B^2 * A.derivative - A*(B*B.derivative - A*B*J51 h f h - h*tailL h f A B)

include N in
theorem evL (hy:h.derivative=0) (fy:f.derivative=dXBi h)
    (y : E) (dy : V(y) f=V(y) h*d.d1 y)
    (aT : V(y) B=V(y) A * (V(y) h ^3*d.d2 y)) :
    V(y) (diffL h f A B)=0 ∧ V(y) (hasseL h f A B)=0 := by
  obtain ⟨z1,z2⟩:=evZ N hy fy y dy
  constructor
  · unfold diffL
    simp only [map_sub,map_mul,map_pow,evD N y dy B,evD N y dy A,aT,←z1,d.m1]
    ring
  · have j := evJ N y dy B
    have k := evJ N y dy A
    rw [aT,d.m2] at j
    unfold hasseL tailL
    simp only [map_add,map_sub,map_mul,map_pow,evD N y dy A,aT,←z1]
    rw [←z1] at z2
    linear_combination
      -V(y) A^2*V(y) h*j +
      V(y) A^2*V(y) h*(V(y) h ^3*d.d2 y)*k -
      V(y) A^3*z2

omit [CharP K 2] in
theorem dy0 {R : Type} [CommRing R] [IsDomain R] (P:R[X]) (h:P∣P.derivative) :
    P.derivative=0 := by
  by_contra n
  apply (degree_derivative_lt (p:=P) (by intro hp;rw [hp,derivative_zero] at n;exact n rfl)).not_ge
  exact degree_le_of_dvd h n

omit [CharP K 2] in
theorem dx0 (A:BiPoly K) (h:A∣dXBi A) : dXBi A=0 := by
  by_contra n
  obtain ⟨Q,hq⟩:=h
  have u := mul_ne_zero_iff.mp (hq ▸ n : A*Q≠0)
  have bd : (dXBi A).natDegree ≤ A.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    rw [coeff_dXBi,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]
  rw [hq,natDegree_mul u.1 u.2] at bd
  have eq := eq_C_of_natDegree_eq_zero (p:=Q) (by omega)
  rw [eq] at hq
  have a : ∀j:ℕ,(A.coeff j)∣(A.coeff j).derivative := by
    intro j
    exact ⟨Q.coeff 0,by rw [←coeff_dXBi,hq,coeff_mul_C]⟩
  apply n
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_zero,coeff_dXBi,dy0 _ (a i)]

omit [CharP K 2] in
theorem denFlat (hn : h≠0) (an : A≠0) (rel : IsRelPrime A B)
    (di : diffL h f A B=0) (ha : hasseL h f A B=0) :
    A.derivative=0 ∧ dXBi A=0 := by
  unfold hasseL at ha
  have r : IsRelPrime A (B^2):=rel.pow_right
  have ay := dy0 A (r.dvd_of_dvd_mul_left (z:=A.derivative)
    ⟨_,sub_eq_zero.mp ha⟩)
  rw [ay,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at ha
  have cap := ha.resolve_left an
  refine ⟨ay,dx0 A (r.dvd_of_dvd_mul_left (z:=dXBi A) ?_)⟩
  refine ⟨B*dXBi B + f*tailL h f A B - A*B*J51 h f f,?_⟩
  apply mul_left_cancel₀ hn
  unfold diffL at di
  unfold D51 μ51 at di
  rw [ay,mul_zero,add_zero] at di
  linear_combination -B*di + A*f*cap

end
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
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

theorem bare (hn : h≠0) (hy:h.derivative=0)
    (rr:h*Γ=R^2) (ff:h∣f*Γ) (dr:h*D51 h f R=R^2) : h∣Γ := by
  obtain ⟨P,Q,c,pr,rc,hc⟩:=UniqueFactorizationMonoid.exists_reduced_factors' R h hn
  replace hc : h=Q*c := hc.symm.trans (mul_comm _ _)
  replace rc : R=P*c := rc.symm.trans (mul_comm _ _)
  have cn : c≠0 := by intro n;rw [hc,n,mul_zero] at hn;exact hn rfl
  have qh : Q∣h:=⟨c,hc⟩
  have pq : R*Q=h*P := by rw [rc,hc];ring
  have qp : IsRelPrime Q (P^2):=pr.symm.pow_right
  have qf : Q∣f := by
    obtain ⟨t,ht⟩:=ff
    apply qp.dvd_of_dvd_mul_right
    refine ⟨Q*t,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 cn)
    calc
      _ = f*R^2 := by rw [rc];ring
      _ = h*(f*Γ) := by rw [←rr];ring
      _ = _ := by rw [ht,hc];ring
  have qd : Q∣D51 h f Q := dvd_add (dvd_mul_of_dvd_left qh _) (dvd_mul_of_dvd_left qf _)
  have dn : P^2 + P * D51 h f Q=Q*(dXBi h * P + D51 h f P) := by
    have e:=congrArg (D51 h f) pq
    rw [Dmul,Dmul,show D51 h f h = h*dXBi h by unfold D51;rw [hy,mul_zero,add_zero]] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    calc
      _ = (h*P)^2+h*(h*P)*D51 h f Q := by ring
      _ = h*Q*(D51 h f R*Q+R*D51 h f Q) := by
        rw [←pq]
        linear_combination -Q^2*dr
      _ = _ := by rw [e];ring
  have dq : Q∣P^2:=by
    rw [←add_sub_cancel_right (P^2) (P*D51 h f Q)]
    exact dvd_sub ⟨_,dn⟩ (dvd_mul_of_dvd_right qd P)
  have qr := qp (dvd_refl Q) dq
  obtain ⟨t,ht⟩:=(qr.dvd : Q∣P)
  have hr : R=h*t := by rw [rc,ht,hc];ring
  exact ⟨t^2, mul_left_cancel₀ hn (by rw [rr,hr];ring)⟩

omit [CharP K 2] in
theorem cancelPair (hn : h≠0) (rel : IsRelPrime A B) (p:BiPoly K)
    (ua : h∣p*A) (ub:h∣p*B) : h∣p := by
  obtain ⟨P,Q,c,pr,rc,hc⟩:=UniqueFactorizationMonoid.exists_reduced_factors' p h hn
  have cn : c≠0 := by intro n;rw [←hc,n,zero_mul] at hn;exact hn rfl
  rw [←rc,←hc,mul_assoc] at ua ub
  have u := rel (pr.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp ua))
    (pr.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp ub))
  rw [←rc,←hc]
  exact mul_dvd_mul_left _ u.dvd

structure Pre (h f B g : BiPoly K) : Prop extends Plane51 h f where
  hn : h ≠ 0
  gn : g ≠ 0
  rel : IsRelPrime B (g^2)
  db : D51 h f B = g^2 * μ51 h f
  fit : fitErr h f B g = 0

namespace Pre
variable (u : Pre h f B g)
include u

theorem gamma :
    ∃ Γ : BiPoly K,
      B.derivative + g^2*J51 h f h + h*(D51 h f g)^2=g^2*Γ ∧
      Γ.derivative=0 ∧ dXBi (h*Γ)=0 ∧ h∣f*Γ ∧
      h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f := by
  have eq : B * (B.derivative + g^2*J51 h f h + h*(D51 h f g)^2) =
      h*g^2 * (J51 h f B + dXBi h*g^2*μ51 h f) := CharTwo.add_eq_zero.mp u.fit
  obtain ⟨Γ,hu⟩:=u.rel.symm.dvd_of_dvd_mul_left (y:=B)
    (z:=B.derivative + g^2*J51 h f h + h*(D51 h f g)^2)
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have nz := pow_ne_zero 2 u.gn
  rw [hu,mul_left_comm B,mul_comm h (g^2),mul_assoc] at eq
  have ef := mul_left_cancel₀ nz eq
  refine ⟨Γ,hu,?_,?_,?_,?_⟩
  · have t := congrArg derivative hu
    simp only [map_add,dy2,derivative_mul,sqdy,u.hy,u.toPlane51.py,mul_zero,zero_mul,add_zero,zero_add] at t
    exact (mul_eq_zero.mp t.symm).resolve_left nz
  · have t := congrArg dXBi hu
    simp only [dXBi_add,dXBi_mul,sqdx,mul_zero,zero_mul,add_zero,zero_add] at t
    have x := congrArg derivative u.db
    unfold D51 at x
    rw [map_add,derivative_mul,derivative_mul,u.hy,u.fy,dy2,←dxy,
      derivative_mul,sqdy,u.toPlane51.muy] at x
    apply mul_left_cancel₀ nz
    rw [dXBi_mul]
    linear_combination -h*t+x-dXBi h*hu+
      (h*dXBi h*(D51 h f g)^2+g^2*dXBi h*J51 h f h+
       h*g^2*dXBi (J51 h f h))*CharTwo.two_eq_zero (R:=BiPoly K)
  · apply cancelPair u.hn u.rel
    · refine ⟨f*(J51 h f B + dXBi h*g^2*μ51 h f),?_⟩
      linear_combination f*ef
    · refine ⟨dXBi B+g^2*J51 h f f+f*(D51 h f g)^2,?_⟩
      have e:=u.db
      unfold D51 μ51 at e
      linear_combination -f*hu+e+
        (f*g^2*J51 h f h-h*dXBi B)*CharTwo.two_eq_zero (R:=BiPoly K)
  · linear_combination -ef - (h*dXBi h*g^2*μ51 h f)*CharTwo.two_eq_zero (R:=BiPoly K)

omit [CharP K 2] in
theorem jmul (L:BiPoly K) (ly:L.derivative=0) :
    J51 h f (h*L)=h*J51 h f L+L*J51 h f h+h^2*dXBi h*dXBi L := by
  unfold J51
  simp only [xxmul,hmul,derivative_mul,u.hy,ly,zero_mul,mul_zero,
    add_zero,dxzero]
  ring

theorem residual
    (hu:B.derivative + g^2*J51 h f h + h*(D51 h f g)^2=g^2*Γ)
    (gy:Γ.derivative=0)
    (j:h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f) :
    J51 h f (h*(B.derivative+g^2*J51 h f h))=Γ*(B.derivative+g^2*J51 h f h) := by
  have hh : (dXBi h).derivative=0 := by rw [←dxy,u.hy,dxzero]
  have e := congrArg derivative j
  simp only [u.toPlane51.jy,map_add,derivative_mul,hh,u.hy,sqdy,u.toPlane51.muy,
    gy,zero_mul,mul_zero,zero_add,add_zero] at e
  have ly : (B.derivative+g^2*J51 h f h).derivative=0 := by
    rw [map_add,dy2,derivative_mul,sqdy,u.toPlane51.py,zero_mul,mul_zero,add_zero,add_zero]
  rw [u.jmul _ ly,jadd,jsq,u.toPlane51.jjp,dXBi_add,dXBi_mul,sqdx,zero_mul,zero_add]
  linear_combination e+J51 h f h*hu+
    (h*(dXBi h)^2*g^2*J51 h f h + h^2*dXBi h*g^2*dXBi (J51 h f h))*
      CharTwo.two_eq_zero (R:=BiPoly K)

theorem dr
    (hu:B.derivative + g^2*J51 h f h + h*(D51 h f g)^2=g^2*Γ)
    (gy:Γ.derivative=0)
    (j:h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f)
    (rr:h*Γ=R^2) : h*D51 h f R=R^2 := by
  let L:=B.derivative+g^2*J51 h f h
  let V:=h*D51 h f g+g*R
  have lv:h*L=V^2:=by
    unfold L V
    rw [CharTwo.add_sq,mul_pow,mul_pow,←rr]
    linear_combination h*hu-h^2*(D51 h f g)^2*CharTwo.two_eq_zero (R:=BiPoly K)
  have dv : (D51 h f V)^2=Γ*L:=by
    have jv : J51 h f (h*L)=Γ*L:=u.residual hu gy j
    rw [lv,show J51 h f (V^2)=(D51 h f V)^2 by
       unfold J51 D51;rw [sqxx,sqdy,dxzero,mul_zero,add_zero,sqyy,CharTwo.add_sq,mul_pow,mul_pow]] at jv
    exact jv
  have rv : h*D51 h f V=R*V := by
    apply r_inj
    rw [mul_pow,mul_pow,dv,←lv,←rr];ring
  unfold V at rv
  rw [Dadd,Dmul,Dmul,u.toPlane51.D2,
    show D51 h f h = h*dXBi h by unfold D51;rw [u.hy,mul_zero,add_zero]] at rv
  apply mul_left_cancel₀ u.gn
  linear_combination rv-h^2*dXBi h*D51 h f g*CharTwo.two_eq_zero (R:=BiPoly K)

theorem aligned (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2) : Jet51 h f B g := by
  obtain ⟨Γ,hu,gy,gx,gf,j⟩:=u.gamma
  have y:(h*Γ).derivative=0:=by rw [derivative_mul,u.hy,gy,zero_mul,mul_zero,add_zero]
  obtain ⟨R,rr⟩:=square_of_flat root _ y gx
  obtain ⟨T,ht⟩:=bare u.hn u.hy rr gf (u.dr hu gy j rr)
  refine ⟨u.toPlane51,u.hn,u.gn,⟨T,?_⟩,u.db,u.fit⟩
  rw [hu,ht];ring

end Pre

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
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

theorem squared (p : Plane51 h f) (hn:h≠0) (gn:g≠0) (rel : IsRelPrime B (g^2))
    (di : diffL h f (g^2) B=0) (ha : hasseL h f (g^2) B=0) :
    Pre h f B g := by
  have gd : D51 h f (g^2)=0 := by unfold D51;rw [sqdx,sqdy,mul_zero,mul_zero,add_zero]
  have gj : J51 h f (g^2)=(D51 h f g)^2 := by
    unfold J51 D51
    rw [sqxx,sqdy,dxzero,mul_zero,add_zero,sqyy,CharTwo.add_sq,mul_pow,mul_pow]
  refine ⟨p,hn,gn,rel,?_,?_⟩
  · unfold diffL at di
    rw [gd,mul_zero,sub_zero] at di
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    linear_combination di
  · unfold hasseL tailL at ha
    rw [sqdy,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero,gd,gj] at ha
    have cap:=ha.resolve_left (pow_ne_zero 2 gn)
    unfold fitErr
    linear_combination cap+
      (g^2*B*J51 h f h+h*g^4*dXBi h*μ51 h f+h*B*(D51 h f g)^2)*
      CharTwo.two_eq_zero (R:=BiPoly K)

theorem primitive (p : Plane51 h f) (hn:h≠0) (an:A≠0) (rel : IsRelPrime A B)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (di : diffL h f A B=0) (ha : hasseL h f A B=0) :
    ∃ g : BiPoly K, A=g^2 ∧ Jet51 h f B g := by
  obtain ⟨dy,dx⟩:=denFlat hn an rel di ha
  obtain ⟨g,rfl⟩:=square_of_flat root A dy dx
  have gn:g≠0:=fun eq=>an (by rw [eq,zero_pow (by decide : (2:ℕ)≠0)])
  exact ⟨g,rfl,(squared p hn gn rel.symm di ha).aligned root⟩

omit [CharP K 2] in
theorem degdx (A: BiPoly K) : (dXBi A).natDegree ≤ A.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [coeff_dXBi,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]
omit [CharP K 2] in
theorem degxx (A: BiPoly K) : (Hxx51 A).natDegree ≤ A.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [coeff_Hxx51,coeff_eq_zero_of_natDegree_lt hi,map_zero]

section
omit [CharP K 2]
variable {m n : ℕ} (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
include hm fm

theorem degD (A: BiPoly K) : (D51 h f A).natDegree ≤ m+A.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hm (degdx _)))
    (natDegree_mul_le.trans (Nat.add_le_add fm ?_)))
  exact (natDegree_derivative_le A).trans (Nat.sub_le _ _)

theorem degJ (A: BiPoly K) : (J51 h f A).natDegree ≤ 2*m+A.natDegree := by
  have hp:(h^2).natDegree≤2*m:=by rw [natDegree_pow];omega
  have fp:(f^2).natDegree≤2*m:=by rw [natDegree_pow];omega
  have mp:(h*f).natDegree≤2*m:=natDegree_mul_le.trans (by omega)
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hp (degxx _)))
      (natDegree_mul_le.trans (Nat.add_le_add mp ?_))))
    (natDegree_mul_le.trans (Nat.add_le_add fp ?_)))
  · exact (degdx _).trans ((natDegree_derivative_le A).trans (Nat.sub_le _ _))
  · exact (natDegree_hasseDeriv_le A 2).trans (Nat.sub_le _ _)

theorem degμ : (μ51 h f).natDegree ≤ 4*m := by
  have m1:=degJ hm fm h
  have m2:=degJ hm fm f
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    (natDegree_mul_le.trans ?_)) <;> omega

theorem degL (an:A.natDegree≤ n) (bn:B.natDegree≤ n) :
    (diffL h f A B).natDegree ≤ 2*n+4*m ∧
    (hasseL h f A B).natDegree ≤ 3*n+6*m := by
  have da:=(degD hm fm A).trans (Nat.add_le_add_left an _)
  have db:=(degD hm fm B).trans (Nat.add_le_add_left bn _)
  have ja:=(degJ hm fm A).trans (Nat.add_le_add_left an _)
  have jb:=(degJ hm fm B).trans (Nat.add_le_add_left bn _)
  have μ:=degμ hm fm
  have dxh := (degdx h).trans hm
  have ay := (natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans an)
  have by' := (natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bn)
  have ap:(A^2).natDegree≤2*n:=by rw [natDegree_pow];omega
  have bp:(B^2).natDegree≤2*n:=by rw [natDegree_pow];omega
  have t : (tailL h f A B).natDegree≤2*n+5*m := by
    refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le
          ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ap dxh)) μ)).trans ?_)
          ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add an da)) μ)).trans ?_)))
        ((natDegree_mul_le.trans (Nat.add_le_add bn ja)).trans ?_)))
      ((natDegree_mul_le.trans (Nat.add_le_add an jb)).trans ?_)) <;> omega
  constructor
  · refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_le.trans (Nat.add_le_add an db)).trans ?_)
        ((natDegree_mul_le.trans (Nat.add_le_add bn da)).trans ?_)))
      ((natDegree_mul_le.trans (Nat.add_le_add ap μ)).trans ?_)) <;> omega
  · have s : (B*B.derivative - A*B*J51 h f h - h*tailL h f A B).natDegree ≤ 2*n+6*m := by
      refine (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le.trans (Nat.add_le_add bn by')).trans ?_)
          ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add an bn))
            (degJ hm fm h))).trans ?_)))
        ((natDegree_mul_le.trans (Nat.add_le_add hm t)).trans ?_)) <;> omega
    refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le.trans (Nat.add_le_add bp ay)).trans ?_)
      ((natDegree_mul_le.trans (Nat.add_le_add an s)).trans ?_)) <;> omega
end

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
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

section
include N in
theorem manyLinear {m n : ℕ} (p:Plane51 h f) (hn:h≠0)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
    (C F : BiPoly K) (cn : C≠0)
    (cc:C.natDegree≤ n) (fc:F.natDegree≤ n)
    (s:Finset E) (many : 4*n+15*m< s.card)
    (dy : ∀y∈s,V(y) f=V(y) h*d.d1 y)
    (byT : ∀y∈s,V(y) F=V(y) C*d.d2 y) :
    ∃ B g c : BiPoly K,
      C=c*g^2 ∧ h^3*F=c*B ∧ IsRelPrime B (g^2) ∧ Jet51 h f B g := by
  obtain ⟨B,A,c,rel,eq,ec⟩:=UniqueFactorizationMonoid.exists_reduced_factors' (h^3*F) C cn
  have ca := mul_ne_zero_iff.mp (ec.symm ▸ cn : c*A≠0)
  rw [←ec,natDegree_mul ca.1 ca.2] at cc
  have ac : A.natDegree≤ n+3*m:=by omega
  have bc : B.natDegree≤ n+3*m:=by
    by_cases bn:B=0
    · simp [bn]
    have q:=natDegree_mul_le (p:=h^3) (q:=F)
    rw [←eq,natDegree_mul ca.1 bn,natDegree_pow] at q
    omega
  obtain ⟨dl,hl⟩:=degL hm fm ac bc
  have dl' : (c*diffL h f A B).natDegree< s.card:=by
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hl' : (c*hasseL h f A B).natDegree< s.card:=by
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have ev (y:E) (ys:y∈s) :
      V(y) (c*diffL h f A B)=0 ∧ V(y) (c*hasseL h f A B)=0 := by
    rw [map_mul,map_mul]
    by_cases cy:V(y) c=0
    · rw [cy,zero_mul,zero_mul];trivial
    have aT : V(y) B=V(y) A*(V(y) h^3*d.d2 y):=by
      apply mul_left_cancel₀ cy
      rw [←map_mul,eq,map_mul,map_pow,byT y ys,←ec,map_mul];ring
    obtain ⟨i,j⟩:=evL N p.hy p.fy y (dy y ys) aT
    rw [i,j,mul_zero];trivial
  have dl0 := (mul_eq_zero.mp (sep dl' (fun y ys => (ev y ys).1))).resolve_left ca.1
  have hl0 := (mul_eq_zero.mp (sep hl' (fun y ys => (ev y ys).2))).resolve_left ca.1
  obtain ⟨g,rfl,t⟩:=primitive p hn ca.2 rel.symm root dl0 hl0
  exact ⟨B,g,c,ec.symm,eq.symm,rel,t⟩

end
section
def Z (h : BiPoly K) (d : Hasse E) (y:E) := V(y) h^3*d.d2 y

def skewX (A B : BiPoly K) := A*dXBi B-B*dXBi A
def skewY (A B : BiPoly K) := A*B.derivative-B*A.derivative
def syzygyZ (h f A B : BiPoly K) := h * (B*J51 h f A - A*J51 h f B + A^2*μ51 h f^2)

include N in
theorem squareCompat (p:Plane51 h f) (y:E)
    (dy:V(y) f=V(y) h*d.d1 y) (byZ:V(y) B=V(y) A*Z h d y^2) :
    V(y) (h*skewX A B + f*skewY A B)=0 ∧
    V(y) (syzygyZ h f A B) = V(y) (skewY A B)*Z h d y := by
  have zs : V(y) h*d.d1 (Z h d y)=V(y) (μ51 h f) := (evZ N p.hy p.fy y dy).1
  constructor
  · have eq : h*skewX A B + f*skewY A B=A*D51 h f B - B*D51 h f A := by
      unfold skewX skewY D51;ring
    rw [eq,map_sub,map_mul,map_mul,evD N y dy B,evD N y dy A,byZ,d.m1,d.sq1,mul_zero,zero_add]
    ring
  · have b:=evJ N y dy B
    have a:=evJ N y dy A
    rw [byZ,d.m2,d.sq1,d.sq2,mul_zero,add_zero] at b
    unfold syzygyZ skewY
    simp only [map_add,map_sub,map_mul,map_pow,byZ,←zs]
    change V(y) (J51 h f B) + V(y) h ^2*d.d2 y*V(y) B.derivative=_ at b
    unfold Z at b ⊢
    linear_combination -V(y) A*V(y) h*b + V(y) A*V(y) h*(V(y) h^3*d.d2 y)^2*a

omit [CharP K 2] in
theorem flatPair (an:A≠0) (rel : IsRelPrime A B)
    (ay : skewY A B=0) (ax : skewX A B=0) :
    A.derivative=0 ∧ dXBi A=0 ∧ B.derivative=0 ∧ dXBi B=0 := by
  unfold skewX at ax
  unfold skewY at ay
  have y:=dy0 A (rel.dvd_of_dvd_mul_left (z:=A.derivative)
    ⟨_,(sub_eq_zero.mp ay).symm⟩)
  have x:=dx0 A (rel.dvd_of_dvd_mul_left (z:=dXBi A)
    ⟨_,(sub_eq_zero.mp ax).symm⟩)
  rw [x,mul_zero,sub_zero] at ax
  rw [y,mul_zero,sub_zero] at ay
  exact ⟨y,x,(mul_eq_zero.mp ay).resolve_left an,(mul_eq_zero.mp ax).resolve_left an⟩

omit [CharP K 2] in
theorem remove (c A B:BiPoly K) (cn:c≠0)
    (ay:skewY (c*A) (c*B)=0) (ax:skewX (c*A) (c*B)=0) :
    skewY A B=0 ∧ skewX A B=0 := by
  unfold skewX at ax ⊢
  unfold skewY at ay ⊢
  rw [derivative_mul,derivative_mul] at ay
  rw [dXBi_mul,dXBi_mul] at ax
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 cn)
  · linear_combination ay
  · linear_combination ax

theorem flatRatio {n:ℕ} (an:A≠0)
    (ac : A.natDegree≤ n) (bc : B.natDegree≤ n)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (ay:skewY A B=0) (ax:skewX A B=0) (s:Finset E)
    (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
    ∃ C F : BiPoly K, C≠0 ∧ C.natDegree≤ n ∧ F.natDegree≤ n ∧
       ∀y∈s,V(y) F=V(y) C*Z h d y := by
  obtain ⟨B',A',c,rel,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A an
  have ca := mul_ne_zero_iff.mp an
  obtain ⟨u,v⟩:=remove c A' B' ca.1 ay ax
  obtain ⟨ya,xa,yb,xb⟩:=flatPair ca.2 rel.symm u v
  obtain ⟨a,rfl⟩:=square_of_flat root A' ya xa
  obtain ⟨b,rfl⟩:=square_of_flat root B' yb xb
  have aa : a≠0:=fun e=>ca.2 (by rw [e,zero_pow (by decide : (2:ℕ)≠0)])
  refine ⟨c*a,c*b,mul_ne_zero ca.1 aa,?_,?_,?_⟩
  · rw [natDegree_mul ca.1 ca.2,natDegree_pow] at ac
    exact natDegree_mul_le.trans (by omega)
  · by_cases bn:b=0
    · simp [bn]
    rw [natDegree_mul ca.1 (pow_ne_zero 2 bn),natDegree_pow] at bc
    exact natDegree_mul_le.trans (by omega)
  · intro y hy
    have e:=byZ y hy
    simp only [map_mul,map_pow] at e ⊢
    apply CharTwo.add_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp
    rw [CharTwo.add_sq, mul_pow, mul_pow, mul_pow]
    linear_combination V(y) c*e +
      (V(y) c^2*V(y) a^2*Z h d y^2)*CharTwo.two_eq_zero (R:=E)

end
section
include N in
theorem squareDrop {m n:ℕ} (p:Plane51 h f) (hn:h≠0)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
    (an:A≠0) (ac:A.natDegree≤ n) (bc:B.natDegree≤ n)
    (s:Finset E) (many : 2*n+m< s.card)
    (dy : ∀y∈s,V(y) f=V(y) h*d.d1 y)
    (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
    ∃ C F : BiPoly K, C≠0 ∧ C.natDegree≤2*n+9*m ∧ F.natDegree≤2*n+9*m ∧
       ∀y∈s,V(y) F=V(y) C*Z h d y := by
  have cmp (y:E) (ys:y∈s):=squareCompat N p y (dy y ys) (byZ y ys)
  by_cases sy:skewY A B=0
  · have sx : skewX A B=0:=by
      have ex : ∀y∈s,V(y) (h*skewX A B)=0 := by
        intro y ys
        have eq:=(cmp y ys).1
        rw [sy,mul_zero,add_zero] at eq
        exact eq
      by_cases sh:h*skewX A B=0
      · exact (mul_eq_zero.mp sh).resolve_left hn
      have bd : (skewX A B).natDegree≤2*n := by
        refine (natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le.trans (Nat.add_le_add ac ((degdx B).trans bc))).trans ?_)
          ((natDegree_mul_le.trans (Nat.add_le_add bc ((degdx A).trans ac))).trans ?_)) <;> omega
      exact False.elim (sh (sep (lt_of_le_of_lt natDegree_mul_le (by omega)) ex))
    obtain ⟨C,F,cn,cc,fc,y⟩:=flatRatio an ac bc root sy sx s byZ
    exact ⟨C,F,cn,by omega,by omega,y⟩
  refine ⟨skewY A B,syzygyZ h f A B,sy,?_,?_,fun y ys=>(cmp y ys).2⟩
  · have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
    have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
    refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le.trans (Nat.add_le_add ac db)).trans ?_)
      ((natDegree_mul_le.trans (Nat.add_le_add bc da)).trans ?_)) <;> omega
  · have ja:=degJ hm fm A
    have jb:=degJ hm fm B
    have ja' := natDegree_mul_le.trans (Nat.add_le_add bc ja)
    have jb' := natDegree_mul_le.trans (Nat.add_le_add ac jb)
    have μ := degμ hm fm
    have q : (A^2*μ51 h f ^2).natDegree≤2*n+8*m:=by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow,natDegree_pow];omega
    have r : (B*J51 h f A - A*J51 h f B).natDegree ≤ 2*n+8*m :=
      (natDegree_sub_le _ _).trans (max_le (ja'.trans (by omega)) (jb'.trans (by omega)))
    exact (natDegree_mul_le.trans (Nat.add_le_add hm
      ((natDegree_add_le _ _).trans (max_le r q)))).trans (by omega)

end
section
structure Recovered (d:Hasse E) (h f B g : BiPoly K) (n:ℕ) (s:Finset E) : Prop where
  jet : Jet51 h f B g
  rel : IsRelPrime B (g^2)
  bn : B.natDegree≤ n
  gn : 2*g.natDegree≤ n
  track : ∃ c : BiPoly K, c≠0 ∧ c.natDegree≤ n ∧
    ∀y∈s,V(y) c*V(y) B=V(y) c*V(y) g^2*Z h d y

include N in
theorem recover {m n : ℕ} (p:Plane51 h f) (hn:h≠0)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
    (C F : BiPoly K) (cn : C≠0)
    (cc:C.natDegree≤ n) (fc:F.natDegree≤ n)
    (s:Finset E) (many : 4*n+27*m< s.card)
    (dy : ∀y∈s,V(y) f=V(y) h*d.d1 y)
    (q : ∀y∈s,V(y) F=V(y) C*Z h d y) :
    ∃ B g : BiPoly K, Recovered d h f B g (n+3*m) s := by
  have hn3 := pow_ne_zero 3 hn
  have hc : (h^3*C).natDegree≤ n+3*m:=by
    rw [natDegree_mul hn3 cn,natDegree_pow];omega
  have job (y:E) (ys:y∈s) : V(y) F=V(y) (h^3*C)*d.d2 y := by
    rw [q y ys,Z,map_mul,map_pow];ring
  obtain ⟨B,g,c,ec,ef,rel,jet⟩:=manyLinear N p hn root hm fm (h^3*C) F
    (mul_ne_zero hn3 cn) hc (fc.trans (by omega)) s (by omega) dy job
  have nn := mul_ne_zero hn3 cn
  rw [ec] at nn hc
  have cn' := left_ne_zero_of_mul nn
  rw [natDegree_mul cn' (pow_ne_zero 2 jet.gn),natDegree_pow] at hc
  refine ⟨B,g,jet,rel,?_,by omega,c,cn',by omega,?_⟩
  · by_cases bn:B=0
    · simp [bn]
    have q:=natDegree_mul_le (p:=h^3) (q:=F)
    rw [ef,natDegree_mul cn' bn,natDegree_pow] at q
    omega
  · intro y ys
    have e:=congrArg (V(y)) ec
    rw [map_mul,map_mul,map_pow,map_pow] at e
    rw [←map_mul,←ef,map_mul,map_pow,q y ys]
    linear_combination Z h d y*e

def common (h : BiPoly K) (d : Hasse E) (s:Finset E) (A B C : BiPoly K) :=
  ∀y∈s,V(y) C=V(y) A * Z h d y ^2+V(y) B*Z h d y

omit [CharP K 2] in
theorem eliminate {s:Finset E} {C A' B' C':BiPoly K}
    (r:common h d s A B C) (r':common h d s A' B' C') :
    ∀y∈s,V(y) (A*C'-A'*C)=V(y) (A*B'-A'*B)*Z h d y := by
  intro y ys
  simp only [map_sub,map_mul,r y ys,r' y ys];ring

include N in
theorem quadratic {m n:ℕ} (p:Plane51 h f) (hn:h≠0)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
    (s:Finset E) (many : 8*n+63*m< s.card)
    (dy : ∀y∈s,V(y) f=V(y) h*d.d1 y)
    {C : BiPoly K} (r:common h d s A B C)
    (ac:A.natDegree≤ n) (bc:B.natDegree≤ n) (cc:C.natDegree≤ n)
    (good : (A=0 ∧ B≠0) ∨ (B=0 ∧ A≠0) ∨
      ∃A' B' C',common h d s A' B' C' ∧ A'.natDegree≤ n ∧ B'.natDegree≤ n ∧
        C'.natDegree≤ n ∧ A*B'≠A'*B) :
    ∃F g:BiPoly K, Recovered d h f F g (2*n+12*m) s := by
  have jo : ∃ L T : BiPoly K, L≠0 ∧ L.natDegree≤2*n+9*m ∧ T.natDegree≤2*n+9*m ∧
      ∀y∈s,V(y) T=V(y) L*Z h d y := by
    rcases good with ⟨an,bn⟩|⟨bn,an⟩|⟨A',B',C',r',ac',bc',cc',ne⟩
    · refine ⟨B,C,bn,by omega,by omega,?_⟩
      intro y ys
      rw [r y ys,an,map_zero,zero_mul,zero_add]
    · apply squareDrop N p hn root hm fm an ac cc s (by omega) dy
      intro y ys
      rw [r y ys,bn,map_zero,zero_mul,add_zero]
    · refine ⟨_,_,sub_ne_zero.mpr ne,?_,?_,eliminate r r'⟩
      · exact (natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le.trans (Nat.add_le_add ac bc')).trans (by omega))
          ((natDegree_mul_le.trans (Nat.add_le_add ac' bc)).trans (by omega)))
      · exact (natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le.trans (Nat.add_le_add ac cc')).trans (by omega))
          ((natDegree_mul_le.trans (Nat.add_le_add ac' cc)).trans (by omega)))
  obtain ⟨L,T,ln,lc,tc,q⟩:=jo
  rw [show 2*n+12*m=2*n+9*m+3*m by omega]
  exact recover N p hn root hm fm L T ln lc tc s (by omega) dy q

end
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
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

structure Packet (K : Type) [Field K] (M: Type) [AddCommGroup M] [Module K M]
    (k : ℕ) where
  pull : M→ₗ[K] K[X]
  height : ∀u,(pull u).natDegree<2*k
  flat : ∀u,(pull u).derivative=0

namespace Packet
variable {k:ℕ} (p:Packet K M k)
omit [CharP K 2] [FiniteDimensional K M] in
def obs (p:Packet K M k) : M→ₗ[K] (Fin k→ K) :=
  LinearMap.pi (fun i:Fin k=>(lcoeff K (2*i.val)).comp p.pull)

omit [FiniteDimensional K M] in
theorem zero {u:M} (hu:p.obs u=0) : p.pull u=0 := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [coeff_zero]
  by_cases hi : 2*k ≤ i
  · exact coeff_eq_zero_of_natDegree_lt ((p.height u).trans_le hi)
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  · rw [e,←two_mul]
    exact congrFun hu (⟨j,by omega⟩:Fin k)
  · have t:=congrArg (·.coeff (2*j)) (p.flat u)
    rw [coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
      show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
    rw [e]
    exact t
end Packet

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
