import Mathlib
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

-- Source unit ReceiverGenericDenominator6411.lean
section UnitOfReceiverGenericDenominator6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- All but at most one retained seed per distinct pole use exactly the whole reduced pencil denominator. -/
theorem seed_pencil_generic_denominator6411 {L : Type*} [Field L] [IsAlgClosed L]
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (t : κ → L) (inj : Function.Injective t)
    (D U V : L[X]) (dn : D≠0) (primitive : ∀ x:L,D.eval x=0 → U.eval x≠0 ∨ V.eval x≠0)
    (a c : κ → L[X]) (identity : ∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
    ∃ E : Finset κ, E⊆S ∧ E.card≤ D.natDegree ∧
      ∀ z∈S, z∉E → IsCoprime D (U+C (t z)*V) ∧ D∣a z := by
  classical
  let roots := D.roots.toFinset
  let bad := roots.image (fun x => -U.eval x/V.eval x)
  let E := S.filter fun z => t z ∈ bad
  have ecard : E.card≤ bad.card := Finset.card_le_card_of_injOn t
    (fun _ hz => (Finset.mem_filter.mp hz).2) (Set.injOn_of_injective inj)
  refine ⟨E,Finset.filter_subset _ _,ecard.trans ((Finset.card_image_le).trans
     ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
  intro z hz good
  have cop : IsCoprime D (U+C (t z)*V) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
    intro x
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
    by_cases root : D.eval x=0
    · right
      intro zero
      have van : U.eval x + t z*V.eval x=0 := by simpa using zero
      have vn : V.eval x≠0 := by
        intro v
        rw [v,mul_zero,add_zero] at van
        exact (primitive x root).elim (fun u => u van) (fun n => n v)
      have bt : t z= -U.eval x/V.eval x := (eq_div_iff vn).mpr (by linear_combination van)
      apply good
      apply Finset.mem_filter.mpr ⟨hz,?_⟩
      apply Finset.mem_image.mpr
      exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots dn).mpr root),bt.symm⟩
    · exact Or.inl root
  refine ⟨cop,cop.dvd_of_dvd_mul_left ?_⟩
  exact ⟨c z,identity z hz⟩

private theorem remove_common_factors {L : Type*} [Field L] [IsAlgClosed L]
    (D U V : L[X]) (dn : D≠0) : ∃ g d u v : L[X],g≠0 ∧ d≠0 ∧ D=g*d ∧ U=g*u ∧ V=g*v ∧
      ∀ x:L,d.eval x=0 → u.eval x≠0 ∨ v.eval x≠0 := by
  classical
  obtain ⟨u',v',hu,hv,huv⟩ := extract_gcd U V
  let h := gcd U V
  obtain ⟨d',h',hd,hh,hdh⟩ := extract_gcd D h
  let g := gcd D h
  have gn : g≠0 := fun eq => dn (by simpa [g,eq] using hd)
  have d'n : d'≠0 := fun eq => dn (by simpa [eq] using hd)
  refine ⟨g,d',h'*u',h'*v',gn,d'n,hd,?_,?_,?_⟩
  · change U=g*(h'*u'); rw [←mul_assoc,←hh]; exact hu
  · change V=g*(h'*v'); rw [←mul_assoc,←hh]; exact hv
  intro x dx
  have elim1 := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
    ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
  have elim2 := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
    ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
  simp only [aeval_def,Algebra.algebraMap_self,eval₂_id] at elim1 elim2
  let n := elim1.resolve_left (not_not_intro dx)
  rw [eval_mul,eval_mul]
  exact elim2.imp (mul_ne_zero n) (mul_ne_zero n)

/-- A large family carrying a rational pencil of bounded degree admits a seed-independent reduced denominator of the original one-label degree. -/
theorem seed_pencil_primitive_cap6411 {L : Type*} [Field L] [IsAlgClosed L]
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (t : κ → L) (inj : Function.Injective t)
    (D U V : L[X]) (dn : D≠0) (max : ℕ) (many : D.natDegree< S.card)
    (a c : κ → L[X]) (an : ∀ z∈S,a z≠0) (bound : ∀ z∈S,(a z).natDegree≤ max)
    (identity : ∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
    ∃ (d u v : L[X]) (E:Finset κ),d≠0 ∧ d.natDegree≤ max ∧ E⊆S ∧ E.card≤ d.natDegree ∧
      (∀ z∈S,(u+C (t z)*v)*a z=d*c z) ∧ (∀ z∈S, z∉E → IsCoprime d (u+C (t z)*v) ∧ d∣a z) := by
  classical
  obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩ := remove_common_factors D U V dn
  have rep (z:κ) (hz:z∈S) : (u+C (t z)*v)*a z=d*c z := by
    have h := identity z hz
    rw [dd,uu,vv] at h
    apply mul_left_cancel₀ gn
    linear_combination h
  obtain ⟨E,sub,card,good⟩ := seed_pencil_generic_denominator6411 S t inj d u v dn' prim a c rep
  have le : d.natDegree≤ D.natDegree := natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ dn
  have alive : ∃ z∈S,z∉E := by
    by_contra! dead
    have all : S⊆E := fun _ hz => dead _ hz
    have hcard := Finset.card_le_card all
    omega
  obtain ⟨z,hz,keep⟩ := alive
  exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (an z hz)).trans
    (bound z hz),sub,card,rep,good⟩

#print axioms seed_pencil_primitive_cap6411
#print axioms seed_pencil_generic_denominator6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverGenericDenominator6411

-- Source unit ReceiverPencil6411.lean
section UnitOfReceiverPencil6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411

variable {K : Type*} [Field K] [CharP K 2]
set_option autoImplicit false
set_option maxHeartbeats 1200000

private lemma dFrob4 (p : K[X]) : (p^4).derivative=0 := by
  rw [derivative_pow]
  have h2 : (2 : K)=0 := CharP.cast_eq_zero _ 2
  have h4 : (4 : K)=0 := by linear_combination 2*h2
  simp [h4]

private lemma expandReceiver (a c b t N : K[X]) (μ : K) (h : C μ*b^4=(a^3*(N*c)).derivative) :
    C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative := by
  rw [show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,dFrob4,zero_mul,zero_add,←h]
  ring

/-- The rational receiver itself is affine in the unfrobenized seed coordinate. -/
theorem receiver_secant (a b c u v w x y z N : K[X]) (l m n μ : K) (hn : μ≠0)
    (r0 : C μ*x^4=(a^3*(N*u)).derivative)
    (r1 : C μ*y^4=(b^3*(N*v)).derivative)
    (r2 : C μ*z^4=(c^3*(N*w)).derivative)
    (sec : C (l^4)*u*b*c + C (m^4)*v*c*a + C (n^4)*w*a*b = 0) :
    C l*x*b*c + C m*y*c*a + C n*z*a*b = 0 := by
  have f0 := expandReceiver a u x (b*c) N μ r0
  have f1 := expandReceiver b v y (c*a) N μ r1
  have f2 := expandReceiver c w z (a*b) N μ r2
  have cs (s : K) (h : K[X]) : (C s*h).derivative=C s*h.derivative := by simp
  have df := congrArg Polynomial.derivative (show
      C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
      C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
      C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
    linear_combination (a*b*c)^3*N*sec)
  simp only [derivative_add,cs,derivative_zero] at df
  rw [←f0,←f1,←f2] at df
  simp only [map_pow] at df
  have frob (p q : K[X]) : (p+q)^4=p^4+q^4 := by
    simpa using add_pow_char_pow p q 2 2
  have hpow : C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0 := by
    simp only [frob,mul_pow]
    linear_combination df
  exact (pow_eq_zero_iff (by decide : 4≠0)).mp ((mul_eq_zero.mp hpow).resolve_left (C_ne_zero.mpr hn))

/-- Clearing a representation whose numerator and denominator are coprime strengthens one divisibility order to two. -/
theorem coprime_den_square {L : Type*} [Field L] (a b u d : L[X]) (an : a≠0)
    (q : a∣b^2) (cop : IsCoprime d u) (div : d∣a) (rep : u*a=d*b) : d^2∣a := by
  obtain ⟨g,ag⟩:=div
  have gn : g≠0 := fun hg => an (by simp [ag,hg])
  have dn : d≠0 := fun hd => an (by simp [ag,hd])
  have bg : b=g*u := by
    apply mul_left_cancel₀ dn
    calc
      d*b=u*a := rep.symm
      _=d*(g*u) := by rw [ag]; ring
  obtain ⟨k,hk⟩:=q
  have raw : d∣g*u^2 := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ gn
    calc
      g*(g*u^2)=(g*u)^2 := by ring
      _=b^2 := congrArg (fun p : L[X] => p^2) bg.symm
      _=a*k := hk
      _=g*(d*k) := by rw [ag]; ring
  obtain ⟨l,hg⟩:=(cop.pow_right (n:=2)).dvd_of_dvd_mul_right raw
  exact ⟨l,by rw [ag,hg]; ring⟩

theorem raw_den_dvd_receiver_square (a c b N : K[X]) (μ : K) (hm : μ≠0)
    (h : C μ*b^4=(a^3*(N*c)).derivative) : a∣b^2 := by
  classical
  have d2 : a^2∣(a^3*(N*c)).derivative := by
    rw [derivative_mul,derivative_pow]
    refine ⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
    ring
  rw [←h] at d2
  have unit : IsUnit (C μ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [←pow_mul]
  exact unit.dvd_mul_left.mp d2

/-- Every reduced denominator of the receiver has its square dividing the original leading form. -/
theorem reduced_den_square (a c b N : K[X]) (μ : K) (ha : a ≠ 0) (hm : μ ≠ 0)
    (h : C μ*b^4 = (a^3*(N*c)).derivative) :
    ∃ d u : K[X], d≠0 ∧ IsCoprime d u ∧ b*d=a*u ∧ d^2 ∣ a ∧ 2*d.natDegree ≤ a.natDegree := by
  classical
  have hsq : a^2 ∣ (a^3*(N*c)).derivative := by
    rw [derivative_mul,derivative_pow]
    refine ⟨(C (3:K))*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
    ring
  have hc : IsUnit (C μ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
  rw [←h] at hsq
  have h4 : a^2 ∣ (b^2)^2 := by
    rw [←pow_mul]; exact (hc.dvd_mul_left).mp hsq
  have h2 : a ∣ b^2 := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp h4
  obtain ⟨d,u,ad,bu,du⟩ := extract_gcd a b
  let g:=gcd a b
  have gn : g≠0 := fun h0 => ha (by simpa [g,h0] using ad)
  have dn : d≠0 := fun h0 => ha (by simpa [h0] using ad)
  have cop : IsCoprime d u := (gcd_isUnit_iff_isRelPrime.mp du).isCoprime
  obtain ⟨k,hk⟩:=h2
  have cancel : g*u^2=d*k := by
    apply mul_left_cancel₀ gn
    change g*(g*u^2)=g*(d*k)
    calc
      _=(g*u)^2 := by ring
      _=a*k := by rwa [←bu]
      _=_ := by rw [ad]; ring
  have raw : d∣g*u^2 := ⟨k,cancel⟩
  have div : d∣g := (cop.pow_right (n:=2)).dvd_of_dvd_mul_right raw
  obtain ⟨l,gl⟩:=div
  have sq : d^2∣a := ⟨l,by calc
    a = g*d := ad
    _ = d^2*l := by rw [gl]; ring⟩
  have deg := natDegree_le_of_dvd sq ha
  rw [natDegree_pow] at deg
  refine ⟨d,u,dn,cop,?_,sq,deg⟩
  calc
    b*d=(g*u)*d := congrArg (fun v : K[X] => v*d) bu
    _=(g*d)*u := by ring
    _=a*u := congrArg (fun t : K[X] => t*u) ad.symm

/-- Removing the square common factor in characteristic two preserves the receiver derivative identity.
The remaining leading form still contains the reduced denominator once. -/
theorem coprime_den_cube (a b u d c N : K[X]) (μ : K) (hm : μ≠0) (an : a≠0)
    (h : C μ*b^4=(a^3*(N*c)).derivative)
    (cop : IsCoprime d u) (div : d∣a) (rep : u*a=d*b) : d^3 ∣ a := by
  classical
  have sq := coprime_den_square a b u d an (raw_den_dvd_receiver_square a c b N μ hm h) cop div rep
  obtain ⟨e,ae⟩:=sq
  have dn : d≠0 := fun hd => an (by simp [ae,hd])
  have en : e≠0 := fun he => an (by simp [ae,he])
  have be : b=d*e*u := by
    apply mul_left_cancel₀ dn
    calc
      d*b=u*a := rep.symm
      _=d*(d*e*u) := by rw [ae]; ring
  have ds : (d^6).derivative=0 := by
    rw [derivative_pow]
    have h2 : (2:K)=0 := CharP.cast_eq_zero _ 2
    have h6 : (6:K)=0 := by linear_combination 3*h2
    simp [h6]
  have extracted : C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative := by
    apply mul_left_cancel₀ (pow_ne_zero 4 dn)
    calc
      d^4*(C μ*(e*u)^4)=C μ*b^4 := by rw [be]; ring
      _=(a^3*(N*c)).derivative := h
      _=d^4*(d^2*(e^3*(N*c)).derivative) := by
        rw [ae,show (d^2*e)^3*(N*c)=d^6*(e^3*(N*c)) by ring,derivative_mul,ds,zero_mul,zero_add]
        ring
  have fac : e^2∣(e^3*(N*c)).derivative := by
    rw [derivative_mul,derivative_pow]
    exact ⟨C (3:K)*e.derivative*(N*c)+e*(N*c).derivative, by ring⟩
  obtain ⟨k,hk⟩:=fac
  have step : d^2 ∣ C μ*(e^2*(u^2)^2) := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 en)
    calc
      e^2*(C μ*(e^2*(u^2)^2))=C μ*(e*u)^4 := by ring
      _=d^2*(e^3*(N*c)).derivative := extracted
      _=e^2*(d^2*k) := by rw [hk]; ring
  have unit : IsUnit (C μ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm)
  have divide : d^2 ∣ (e*(u^2))^2 := by
    rw [mul_pow]; exact unit.dvd_mul_left.mp step
  have du := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp divide
  obtain ⟨l,el⟩ := (cop.pow_right (n:=2)).dvd_of_dvd_mul_right du
  exact ⟨l, by rw [ae,el]; ring⟩

#print axioms coprime_den_cube
#print axioms receiver_secant
#print axioms reduced_den_square
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end UnitOfReceiverPencil6411
