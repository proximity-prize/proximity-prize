import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47

-- Source unit FourthSquareLift47.lean
section UnitOfFourthSquareLift47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

theorem LL_zero (κ P : K[X]) (kd : κ.natDegree≤0) :
    L κ (L κ P)=0 := by
  have hd : κ.derivative=0 := derivative_of_natDegree_zero (by omega)
  have h₂ : hasseDeriv 2 κ=0 := by
    obtain ⟨k,ke⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero kd)
    rw [←ke]
    simp [hasseDeriv_C]
  have e := LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 2) P
  simp only [LinearMap.comp_apply,LinearMap.smul_apply] at e
  change _ = 6 • _ at e
  have z : ((6:ℕ):K[X])=0 := (CharP.cast_eq_zero_iff _ 2 6).mpr (by decide)
  rw [nsmul_eq_mul,z,zero_mul] at e
  have f := LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at f
  change _ = 3 • _ at f
  have o : ((3:ℕ):K[X])=1 := by
    have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
    norm_cast at two ⊢
  rw [nsmul_eq_mul,o,one_mul] at f
  unfold L
  simp only [map_add,hasse2_mul,hd,h₂,e,f,derivative_hasse2,derivative_mul,
    derivative_twice_zero,mul_zero,zero_mul,zero_add,add_zero]
  exact CharTwo.add_self_eq_zero _

theorem delta_product (κ S P : K[X]) :
    L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P := by
  unfold L
  rw [hasse2_mul,derivative_mul]
  ring

theorem inverse_delta (κ S M x : K[X]) (mn : M≠0) (flat : L κ M=0)
    (id : S*M=x^4) :
    S*L κ S+S.derivative^2=0 := by
  have a := congrArg (L κ) id
  have b := congrArg derivative id
  have d : L κ (x^4)=0 := by rw [L,hasse2_fourth,derivative_fourth,mul_zero,zero_add]
  rw [delta_product,flat,mul_zero,zero_add,d] at a
  rw [derivative_mul,derivative_fourth] at b
  apply mul_right_cancel₀ mn
  linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])

theorem double_support (κ A P : K[X]) (an : A≠0)
    (cop : IsCoprime A A.derivative)
    (id : A*P*L κ (A*P)+(A*P).derivative^2=0) :
    A^2∣P := by
  have sf : Squarefree A := by
    intro x h
    obtain ⟨y,e⟩ := h
    apply cop.isUnit_of_dvd'
    · exact ⟨x*y,by rw [e];ring⟩
    · refine ⟨x*y.derivative,?_⟩
      rw [show A=x^2*y by rw [e];ring,derivative_mul,derivative_square]
      ring
  have d : A∣(A*P).derivative^2 := by
    refine ⟨P*L κ (A*P),?_⟩
    linear_combination id - A*P*L κ (A*P)*CharTwo.two_eq_zero (R:=K[X])
  have d1 := (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp d
  rw [derivative_mul] at d1
  have ap : A∣P := cop.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right A _)).mp d1)
  obtain ⟨Q,e⟩ := ap
  rw [e,show A*(A*Q)=A^2*Q by ring,delta_product,derivative_square,
    zero_mul,add_zero,derivative_mul,derivative_square,zero_mul,zero_add,
    show L κ (A^2)=A.derivative^2 by rw [L,hasse2_square,derivative_square,mul_zero,add_zero]] at id
  have h : (A.derivative*Q)^2=A*(A*(Q*L κ Q+Q.derivative^2)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 an)
    linear_combination id - A^4*(Q*L κ Q+Q.derivative^2)*CharTwo.two_eq_zero (R:=K[X])
  have aq := (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp (show A∣(A.derivative*Q)^2 from ⟨_,h⟩)
  obtain ⟨v,vh⟩ := cop.dvd_of_dvd_mul_left aq
  exact ⟨v,by rw [e,vh];ring⟩

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareLift47

-- Source unit FourthSquareWide47.lean
section UnitOfFourthSquareWide47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

private theorem factorDen47 {F : Type*} [Field F] [CharP F 2] (a : F[X]) (an : a≠0) :
    ∃ c : F[X], c≠0 ∧ c*denominator a=a := by
  let c := EuclideanDomain.gcd a a.derivative
  have ca : c∣a := EuclideanDomain.gcd_dvd_left _ _
  have cn : c≠0 := by intro n;rw [n] at ca;exact an (zero_dvd_iff.mp ca)
  exact ⟨c,cn,EuclideanDomain.mul_div_cancel' cn ca⟩

private theorem wide_deg (a b l c A : K[X]) (cn : c≠0) (dn : A≠0) (bn : b≠0) (ln : l≠0)
    (ad : a.natDegree≤308000) (bd : b.natDegree≤308000)
    (ld : l.natDegree≤9150) (wide : 250000≤ A.natDegree)
    (f : c*A=a) (d : A^2∣c*b*l^3) :
    False := by
  have deg := natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero cn bn) (pow_ne_zero _ ln))
  rw [natDegree_pow,natDegree_mul (mul_ne_zero cn bn) (pow_ne_zero _ ln),
      natDegree_mul cn bn,natDegree_pow] at deg
  have dc := congrArg natDegree f
  rw [natDegree_mul cn dn] at dc
  omega

private theorem prod_aux47 (a d c b l r M : K[X])
    (f : c*d=a) (e : a*b*M=l*(r^2)^2) :
    d*(c*b*l^3)*M=(l*r)^4 := by
  linear_combination l^3*e+b*l^3*M*f

theorem wide_zero47 (κ a b l Q R : K[X]) (kd : κ.natDegree≤0)
    (an : a≠0) (bn : b≠0) (ln : l≠0) (flat : R.derivative=0)
    (eq : a*b*L κ Q=l*R^2)
    (ad : a.natDegree≤308000) (bd : b.natDegree≤308000)
    (ld : l.natDegree≤9150) (wide : 250000≤(denominator a).natDegree) :
    L κ Q=0 := by
  by_contra mn
  obtain ⟨r,re⟩ := (derivative_eq_zero_iff_sq _).mp flat
  obtain ⟨c,cn,f⟩ := factorDen47 a an
  have dn := (denominator_nonzero_and_relation _ an).1
  rw [re] at eq
  have prod := prod_aux47 a (denominator a) c b l r (L κ Q) f eq
  have e := inverse_delta κ (denominator a*(c*b*l^3)) (L κ Q) (l*r) mn (LL_zero κ Q kd) prod
  have d := double_support κ (denominator a) (c*b*l^3) dn (reduced_coprime a an) e
  exact wide_deg a b l c _ cn dn bn ln ad bd ld wide f d

theorem wide_op47 (κ a b l : K[X])
    (an : a≠0) (bn : b≠0) (ln : l≠0)
    (ad : a.natDegree≤308000) (bd : b.natDegree≤308000)
    (ld : l.natDegree≤9150) (wide : 250000≤(denominator a).natDegree) :
    op a κ (l*b^3)≠0 := by
  intro hn
  have flat : L κ (a^3*(l*b^3))=0 := by
    have e : L κ (a^3*(l*b^3))=a*op a κ (l*b^3) := by
      unfold L op
      rw [show a^3 = a^2*a by ring]
      simp only [hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
      ring
    rw [e,hn,mul_zero]
  obtain ⟨c,cn,f⟩ := factorDen47 a an
  have dn := (denominator_nonzero_and_relation _ an).1
  have prod : denominator a*(c*b*l^3)*(a^3*(l*b^3))=(a*b*l)^4 := by
    calc
      _ = (c*denominator a)*a^3*b^4*l^4 := by ring
      _ = _ := by rw [f];ring
  have mn := mul_ne_zero (pow_ne_zero 3 an) (mul_ne_zero ln (pow_ne_zero 3 bn))
  have e := inverse_delta κ _ _ _ mn flat prod
  exact wide_deg a b l c _ cn dn bn ln ad bd ld wide f
    (double_support κ (denominator a) (c*b*l^3) dn (reduced_coprime a an) e)

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
theorem zero_label (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0) :
    g.Mz r z=0 := by
  have ln : r.l≠0 := by intro e; exact ndomN (by rw [←r.hl,e,mul_zero])
  obtain ⟨R,rf,_,eq⟩ := g.coeff_square r z hz
  exact wide_zero47 _ _ _ _ _ _ g.kd (f.an z hz) bn ln rf eq (f.ad z hz) (f.bd z hz) r.ld (w z hz)

def M (i : Fin 2) := L g.κ (r.l*s.W i)
theorem m_part (z : K) :
    g.Mz r z=g.M r 0+zc47 q z^2*g.M r 1 := by
  rw [Mz,wz,part,show r.l*(s.W 0+zc47 q z^2*s.W 1)=r.l*s.W 0+(zc47 q z)^2*(r.l*s.W 1) by ring]
  unfold M L
  simp only [map_add,hasse2_mul,zc47_const,hasse2_square,derivative_mul,
    derivative_square,derivative_C,zero_mul,zero_add,zero_pow (by decide : 2≠0)]
  ring

theorem zero_both (w : f.Wide) (hq : q=1∨q=2)
    {x y : K} (hx : x∈S) (hy : y∈S) (bx : f.b x≠0) (byy : f.b y≠0) (ne : x≠y) :
    ∀i,g.M r i=0 := by
  have X₀ := g.zero_label r w x hx bx
  have Y₀ := g.zero_label r w y hy byy
  rw [g.m_part] at X₀ Y₀
  have h : (zc47 q x-zc47 q y)^2*g.M r 1=0 := by
    linear_combination X₀-Y₀ + (zc47 q y^2-zc47 q x*zc47 q y)*g.M r 1*CharTwo.two_eq_zero (R:=K[X])
  have e := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (zc47_unit hq ne).ne_zero)
  rw [e,mul_zero,add_zero] at X₀
  intro i
  fin_cases i
  · exact X₀
  exact e
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareWide47

-- Source unit FourthSquareParts47.lean
section UnitOfFourthSquareParts47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
structure Parts where
  A : Fin 2 → K[X]
  B : Fin 2 → K[X]
  eq : ∀ i, r.l*s.W i=A i^4+Ndom*B i^4

theorem parts (zero : ∀i,L g.κ (r.l*s.W i)=0) : Nonempty (Parts (s:=s) r) := by
  obtain ⟨md,mn,_⟩ := locator_structure
  choose A B eq using fun i => polynomial_fourth_components _ _ g.κ _ mn md
    (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero g.kd)) g.mh (zero i)
  exact ⟨⟨A,B,eq⟩⟩

theorem wp (i : Fin 2) :
    Ndom^3*(r.l*s.W i)=(r.l*(g.t*f.recv i+f.H*g.h i))^4 + g.t^2*r.l^4*s.V i := by
  have e := s.W_eq i
  rw [s.ui,g.dn,g.flat] at e
  have e2 : g.t^2*f.recv i^2+f.H^2*(g.h i)^2=(g.t*f.recv i+f.H*g.h i)^2 := by
    rw [add_pow_char _ _ 2,mul_pow,mul_pow]
  rw [e2,←pow_mul] at e
  rw [←r.hl]
  linear_combination r.l^4*e

theorem ab_small (A B W : K[X]) (e : W=A^4+Ndom*B^4)
    (wd : W.natDegree≤421740) (bn : B≠0) :
    A≠0 ∧ 4*A.natDegree=2097152+4*B.natDegree := by
  have d2 : Ndom*B^4=W+A^4 := by
    rw [e,add_comm (A^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have low := natDegree_add_le W (A^4)
  rw [←d2,natDegree_mul ndomN (pow_ne_zero _ bn),locator_degree,natDegree_pow,natDegree_pow] at low
  have d1 : A^4=W+Ndom*B^4 := by
    rw [e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hi := natDegree_add_le W (Ndom*B^4)
  rw [←d1,natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ bn),locator_degree,natDegree_pow] at hi
  refine ⟨?_,by omega⟩
  intro z
  rw [z,natDegree_zero] at low
  omega

namespace Parts
variable {r} (p : Parts (s:=s) r)
theorem adiv (i : Fin 2) : g.t∣(p.A i)^2 := by
  have wz : r.l*s.W i=Ndom*(g.h i)^4+g.t^2*(r.l*s.v i) := by
    rw [W,g.flat,g.dn,←r.hl]
    ring
  have v : Ndom.derivative*(p.A i)^4=g.t^2*
      (Ndom.derivative*(r.l*s.v i)+Ndom*(r.l*s.v i).derivative) := by
    have e := congrArg derivative (p.eq i)
    rw [wz,derivative_add,derivative_mul,derivative_fourth,mul_zero,add_zero,
        derivative_mul,derivative_square,zero_mul,zero_add,
        derivative_add,derivative_fourth,zero_add,derivative_mul (f:=Ndom),
        derivative_fourth,mul_zero,add_zero] at e
    have eq := p.eq i
    rw [wz] at eq
    linear_combination Ndom*e-Ndom.derivative*eq -
      Ndom*g.t^2*(r.l*s.v i).derivative*CharTwo.two_eq_zero (R:=K[X])
  have dn : IsUnit Ndom.derivative := by
    rw [locator_structure.1,isUnit_C,isUnit_iff_ne_zero]
    exact locator_structure.2.1
  have d4 : g.t^2∣(p.A i)^4 :=
    dn.dvd_mul_left.mp ⟨_,v⟩
  rw [show (p.A i)^4=((p.A i)^2)^2 by ring] at d4
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp d4
end Parts
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareParts47

-- Source unit FourthSquarePartsDeg47.lean
section UnitOfFourthSquarePartsDeg47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
namespace Parts
variable {r} (p : Parts (s:=s) r)
include g
theorem degree_A (i : Fin 2) (an : p.A i≠0) :
    2*2097152+4*(p.A i).natDegree ≤ 2*g.t.natDegree + 5462900 := by
  have E := g.wp r i
  rw [p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
      (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
  have e := congrArg derivative E
  rw [derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
    add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_fourth,zero_add,locator_structure.1] at e
  have n := C_ne_zero.mpr locator_structure.2.1
  have d := congrArg natDegree e
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
    natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
    natDegree_C,locator_degree] at d
  have h := natDegree_derivative_le (g.t^2*r.l^4*s.V i)
  have a := natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
  have b := natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
  rw [natDegree_pow,natDegree_pow] at b
  have c := r.ld
  have v := s.vd i
  omega
theorem degree_B (i : Fin 2) (bn : p.B i≠0) :
    4*(p.B i).natDegree + 828556 ≤ 2*g.t.natDegree := by
  have wd := natDegree_mul_le.trans (Nat.add_le_add r.ld (s.W_deg i))
  have h := ab_small _ _ _ (p.eq i) wd bn
  have e := p.degree_A g i h.1
  omega

theorem pair_AB (i j : Fin 2) : p.A i*p.B j=p.A j*p.B i := by
  have E : (p.A i*p.B j+p.A j*p.B i)^4 =
      r.l*s.W i*p.B j^4+r.l*s.W j*p.B i^4 := by
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
    linear_combination -(p.B j)^4*p.eq i-(p.B i)^4*p.eq j-
      Ndom*(p.B i)^4*(p.B j)^4*CharTwo.two_eq_zero (R:=K[X])
  let D := p.A i*p.B j+p.A j*p.B i
  have low (x y : Fin 2) :
      (r.l*s.W x*p.B y^4).natDegree<2*g.t.natDegree ∨ r.l*s.W x*p.B y^4=0 := by
    by_cases h : p.B y=0
    · exact Or.inr (by simp [h])
    have b := p.degree_B g y h
    have d := natDegree_mul_le (p:=r.l*s.W x) (q:=p.B y^4)
    rw [natDegree_pow] at d
    have a := natDegree_mul_le.trans (Nat.add_le_add r.ld (s.W_deg x))
    exact Or.inl (by omega)
  have dv : g.t∣D^2 := by
    unfold D
    rw [add_pow_char _ _ 2,mul_pow,mul_pow]
    exact dvd_add (dvd_mul_of_dvd_left (p.adiv g i) _) (dvd_mul_of_dvd_left (p.adiv g j) _)
  have de : D=0 := by
    by_contra n
    have d := natDegree_le_of_dvd dv (pow_ne_zero _ n)
    rw [natDegree_pow] at d
    change D^4=_ at E
    have de := congrArg natDegree E
    rw [natDegree_pow] at de
    have c := natDegree_add_le (r.l*s.W i*p.B j^4) (r.l*s.W j*p.B i^4)
    rcases low i j with u|u <;> rcases low j i with v|v
    · omega
    · rw [v,add_zero] at de;omega
    · rw [u,zero_add] at de;omega
    · rw [u,v,zero_add] at E;exact pow_ne_zero _ n E
  exact (eq_neg_of_add_eq_zero_left de).trans (CharTwo.neg_eq _)
end Parts
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquarePartsDeg47

-- Source unit FourthSquarePlane47.lean
section UnitOfFourthSquarePlane47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

theorem op_quad (a κ Q : K[X]) (flat : L κ Q=0) : op a κ (a*Q)=0 := by
  apply op_aM
  exact (eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)

theorem shift_op (κ a b c H l t n W R δ : K[X])
    (flat : δ.derivative=0)
    (mh : hasseDeriv 2 (H*l)=κ*(H*l).derivative)
    (wf : L κ (l*W)=0)
    (eq : a*n^4+H*b*t^2*n^2+c*t^4=H^3*a*W)
    (jf : (H*b*t*(R*t+δ*n)).derivative=0) :
    (b*t)^4 * op a κ (H*l*(H*b*R^2+c*δ^2))=
      (H*b*t*(R*t+δ*n))^2 * op a κ (l*b^3) := by
  have E : (b*t)^4*(H*l*(H*b*R^2+c*δ^2))=
      (H*b*t*(R*t+δ*n))^2*(l*b^3)+δ^2*((b*n)^4*(a*(H*l))+(H*b)^4*(a*(l*W))) := by
    rw [mul_pow (H*b*t),add_pow_char _ _ 2]
    linear_combination H*l*b^4*δ^2*eq -
      (H*l*b^4*δ^2*(a*n^4+H*b*t^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
  have u := congrArg (op a κ) E
  have sq (x : K[X]) (h : x.derivative=0) : hasseDeriv 2 (x^2)=0 := by
    rw [hasse2_square,h,zero_pow (by decide : 2≠0)]
  rw [op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_add,op_mul_flat _ _ _ _ (derivative_square _) (sq _ jf),
      op_mul_flat _ _ _ _ (derivative_square _) (sq _ flat),op_add,
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_aM _ _ _ mh,op_quad _ _ _ wf,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
  exact u

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
theorem m1_equality (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0) :
    (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z := by
  obtain ⟨R,_,main,eq⟩ := g.coeff_square r z hz
  have ln : r.l≠0 := by intro e; exact ndomN (by rw [←r.hl,e,mul_zero])
  rw [g.zero_label r w z hz bn,mul_zero] at eq
  have n := sq_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left ln)
  rw [n,mul_zero] at main
  exact (eq_neg_of_add_eq_zero_right main.symm).trans (CharTwo.neg_eq _)

theorem row_actual (z : K) (hz : z∈S) :
    f.a z*(g.nz z)^4+f.H*f.b z*g.t^2*(g.nz z)^2+f.c z*g.t^4=
      f.H^3*f.a z*s.wz z := by
  have e := (s.eq_row z hz).1
  rw [g.dn,g.nz_sq] at e
  linear_combination g.t^2*e - f.a z*g.wz_main z +
    (g.t^4*f.c z - f.a z*g.t^2*part s.V (C (z^q)^4))*CharTwo.two_eq_zero (R:=K[X])

def twist (z : K) (σ : KerD45Syzygy D) := f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
theorem twist_flat (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0)
    (σ : KerD45Syzygy D) (b : f.H*f.b z=D.gj 1)
    (m1 : r.M1 z=Mi D 1) : (g.twist z σ).derivative=0 := by
  have e := g.m1_equality r w z hz bn
  rw [m1] at e
  have e' : (f.H*f.b z*σ.R).derivative=delta σ*Mi D 1 := by
    rw [b]
    exact syzygy_derivative σ 1
  rw [twist,show f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)=
      g.t^2*(f.H*f.b z*σ.R)+delta σ*(f.H*f.b z*g.t*g.nz z) by ring,
      derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,e',
      derivative_mul (f:=delta σ),show (delta σ).derivative=0 from derivative_comp_square _,
      zero_mul,zero_add,e]
  linear_combination g.t^2*delta σ*Mi D 1*CharTwo.two_eq_zero (R:=K[X])

theorem op_eq (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0)
    (σ : KerD45Syzygy D) (a : f.a z=D.gj 2) (b : f.H*f.b z=D.gj 1)
    (c : f.c z=D.gj 0) (m1 : r.M1 z=Mi D 1) :
    (f.b z*g.t)^4*OpSite σ g.κ=(g.twist z σ)^2*op (f.a z) g.κ (r.l*f.b z^3) := by
  have h := shift_op g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
    (delta σ) (derivative_comp_square _) (by rw [r.hl];exact g.mh)
    (g.zero_label r w z hz bn) (g.row_actual z hz) (g.twist_flat r w z hz bn σ b m1)
  unfold OpSite
  rw [←a,←b,←c,←r.hl]
  exact h
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquarePlane47

-- Source unit FourthSquarePlaneDeriv47.lean
section UnitOfFourthSquarePlaneDeriv47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
namespace Square
variable {s} (g : s.Square) (r : f.Rich)
theorem plane_eq (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0)
    (σ : KerD45Syzygy D) (a : f.a z=D.gj 2) (b : f.H*f.b z=D.gj 1)
    (c : f.c z=D.gj 0) (m1 : r.M1 z=Mi D 1) (op : OpSite σ g.κ=0) :
    σ.R*g.t=delta σ*g.nz z := by
  have ln : r.l≠0 := by intro e; exact ndomN (by rw [←r.hl,e,mul_zero])
  have no := wide_op47 g.κ _ _ _ (f.an z hz) bn ln (f.ad z hz) (f.bd z hz) r.ld (w z hz)
  have e := g.op_eq r w z hz bn σ a b c m1
  rw [op,mul_zero] at e
  have j := sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no)
  have d := (mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn bn) g.tn)
  exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)


theorem row_actual_v (z : K) (hz : z∈S) :
    f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z := by
  have e := (s.eq_row z hz).1
  rw [g.dn,g.nz_sq] at e
  exact e
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquarePlaneDeriv47

-- Source unit FourthGOp47.lean
section UnitOfFourthGOp47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
open AlphaTerminalLog6430
local notation "E" => FractionRing K[X]

theorem clear_normal47 (S : KerD45Syzygy D)
    (κ : K[X]) (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (R T : E) (normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    OpSite S κ=0 := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  obtain ⟨Nr,Dr,drn,hr⟩ := IsFractionRing.div_surjective K[X] R
  obtain ⟨Nt,Dt,dtn,ht⟩ := IsFractionRing.div_surjective K[X] T
  let d := δ*Dr*Dt
  let v := S.R*Dr*Dt
  let r := Nr*δ*Dt
  let t := Nt*δ*Dr
  have nz (f : K[X]) (fn : f ≠ 0) : planeMap f ≠ 0 :=
    fun h => fn ((IsFractionRing.injective K[X] E) (by simpa using h))
  have dnδ : δ ≠ 0 := fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have dnDr := nonZeroDivisors.ne_zero drn
  have dnDt := nonZeroDivisors.ne_zero dtn
  have dn : d ≠ 0 := mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
  have dn' := nz d dn
  have δn' := nz δ dnδ
  have Drn' := nz Dr dnDr
  have Dtn' := nz Dt dnDt
  have an' := nz a D.g2_ne_zero
  have hv : planeValue S=planeMap v/planeMap d := by
    change planeMap S.R/planeMap δ = _
    simp only [d,v,map_mul]
    field_simp
  have hR : R=planeMap r/planeMap d := by
    rw [← hr]
    simp only [d,r,map_mul]
    field_simp
  have hT : T=planeMap t/planeMap d := by
    rw [← ht]
    simp only [d,t,map_mul]
    field_simp
  have normalP : a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4 := by
    apply IsFractionRing.injective K[X] E
    simp only [map_add,map_mul,map_pow]
    rw [(mapped_native_contact_forms S).1,hv,hR,hT] at normal
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
    change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
      planeMap c)/planeMap a = _ at normal
    field_simp at normal
    linear_combination normal

  let Q := Dr*Dt
  have clear : (Q^4)*(δ^2*(Ndom*(b*S.R^2+c*δ^2))+S.R^4*(a*Ndom))=
      (Ndom*r)^4*(a*1)+(Ndom*t)^4*(a*Ndom) := by
    unfold r t
    unfold d v r t at normalP
    unfold Q
    linear_combination Ndom*normalP
  have kill := congrArg (op a κ) clear
  have flat : hasseDeriv 2 (δ^2)=0 := by rw [hasse2_square,show δ.derivative=0 from derivative_comp_square _];simp
  have op1 : op a κ (a*1)=0 := op_aM _ _ _ (by simpa using hasse2_fourth (1:K[X]))
  have dnQ := mul_ne_zero dnDr dnDt
  rw [op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_add,op_mul_flat _ _ _ _ (derivative_square _) flat,
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ mh,
      mul_zero,add_zero,op_add,
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_aM _ _ _ mh,op1,mul_zero,mul_zero,zero_add] at kill
  exact (mul_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left (pow_ne_zero _ dnQ))).resolve_left (pow_ne_zero _ dnδ)

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGOp47

-- Source unit FourthGAligned47.lean
section UnitOfFourthGAligned47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

open AlphaTerminalLog6430

theorem fourth_inj47 {F : Type*} [Field F] [CharP F 2] {a b : F} (h : a^4=b^4) : a=b := by
  have E : (a+b)^4=0 := by
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,show (2:ℕ)^2=4 from rfl,h,CharTwo.add_self_eq_zero]
  have z : a+b=0 := by by_contra n;exact pow_ne_zero 4 n E
  exact (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)

theorem polar_inj47 (a b c d : RatK)
    (e : a^4+planeMap Ndom*b^4=c^4+planeMap Ndom*d^4) :
    a=c ∧ b=d := by
  have eq := congrArg rationalDerivative e
  have flat (t : RatK) : rationalDerivative (t^4)=0 := by
    change rationalDerivative (t^(2*2))=0
    rw [pow_mul,rationalDerivative_square]
  rw [rationalDerivative_add,rationalDerivative_add,flat,flat,rationalDerivative_mul,
      rationalDerivative_mul,flat,flat,mul_zero,add_zero,add_zero,
      zero_add,zero_add,rationalDerivative_algebraMap,locator_structure.1] at eq
  have n : planeMap (C (Ndom.coeff 1))≠0 := plane_ne (C_ne_zero.mpr locator_structure.2.1)
  have f := mul_left_cancel₀ n eq
  exact ⟨fourth_inj47 (add_right_cancel (by rw [f] at e;exact e)),fourth_inj47 f⟩

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
namespace Parts
variable {r} (p : Parts (s:=s) r)
def aa (z : K) := part p.A (C (z^q))
def bb (z : K) := part p.B (C (z^q))
include g

omit g in
theorem split_w (z : K) :
    r.l*s.wz z=p.aa z^4+Ndom*p.bb z^4 := by
  unfold aa bb part wz zc47
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
  unfold part
  linear_combination p.eq 0 + (C (z^q))^4*p.eq 1

theorem aadv (z : K) : g.t∣(p.aa z)^2 := by
  rw [aa,part,add_pow_char _ _ 2,mul_pow]
  exact dvd_add (p.adiv g 0) (dvd_mul_of_dvd_right (p.adiv g 1) _)
end Parts

theorem normalized (w : f.Wide) (z : K) (hz : z∈S) (bn : f.b z≠0)
    (σ : KerD45Syzygy D) (a : f.a z=D.gj 2) (b : f.H*f.b z=D.gj 1)
    (c : f.c z=D.gj 0) (m1 : r.M1 z=Mi D 1) (v : GRecord47 σ) :
    planeMap (r.l*s.wz z) =
       (planeMap (g.t*r.l)*v.R)^4+planeMap Ndom*(planeMap (g.t*r.l)*v.T)^4 := by
  have normal := v.input.norm
  have pn := clear_normal47 σ g.κ g.mh _ _ normal
  have e := g.plane_eq r w z hz bn σ a b c m1 pn
  have dn : delta σ≠0 := fun h => σ.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have vn : planeValue σ=planeMap (g.nz z)/planeMap g.t := by
    change planeMap σ.R/planeMap (delta σ)=_
    apply (div_eq_div_iff (plane_ne dn) (plane_ne g.tn)).mpr
    rw [←map_mul,e,mul_comm,map_mul]
  rw [(mapped_native_contact_forms σ).1,vn] at normal
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  rw [←a,←b,←c] at normal
  have an := plane_ne (f.an z hz)
  have tn := plane_ne g.tn
  have hn := plane_ne f.hn
  have row := congrArg planeMap (g.row_actual z hz)
  simp only [map_add,map_mul,map_pow] at row
  rw [←r.hl] at normal
  simp only [map_mul] at normal
  rw [←r.hl,map_mul,map_mul,map_mul]
  field_simp [tn,an] at normal
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) an)
  linear_combination -planeMap r.l*row + planeMap r.l*normal
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGAligned47

-- Source unit FourthGReady47.lean
section UnitOfFourthGReady47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

open AlphaTerminalLog6430
namespace Square
variable {s} (g : s.Square) (r : f.Rich)
structure Prepared where
  p : Parts (s:=s) r
  rows : ∀z∈S,∃D : KerD45Data,∃σ : KerD45Syzygy D,∃v : GRecord47 σ,
      f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧ r.l.natDegree=D.n0+D.n1 ∧
      planeMap (p.aa z)=planeMap (g.t*r.l)*v.R ∧
      planeMap (p.bb z)=planeMap (g.t*r.l)*v.T

theorem prepared (wide : f.Wide) (h : f.GHard47) (hq : q=1∨q=2) (hs : 2≤ S.card) :
    ∃r : f.Rich,Nonempty (g.Prepared r) := by
  obtain ⟨_,_,r,w⟩ := h
  have bn (z : K) (hz : z∈S) : f.b z≠0 := by
    obtain ⟨D,σ,inp,_,b,_⟩ := w z hz
    intro x
    exact inp.nonzero (by rw [←b,x,mul_zero])
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨p⟩ := g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
  refine ⟨r,⟨⟨p,?_⟩⟩⟩
  intro z hz
  obtain ⟨D,σ,inp,a,b,c,m,ld,_⟩ := w z hz
  obtain ⟨v⟩ := grecord47 inp
  have n := g.normalized r wide z hz (bn z hz) σ a b c m v
  rw [p.split_w,map_add,map_pow,map_mul,map_pow] at n
  exact ⟨D,σ,v,a,b,c,ld,polar_inj47 _ _ _ _ n⟩

namespace Prepared
variable {g r} (l : g.Prepared r)
theorem ln : r.l≠0 := by intro z; exact ndomN (by rw [←r.hl,z,mul_zero])
include l
theorem bbn (z : K) (hz : z∈S) : l.p.bb z≠0 := by
  obtain ⟨D,σ,v,_,_,_,_,_,b⟩ := l.rows z hz
  intro h
  have n := mul_ne_zero (plane_ne (mul_ne_zero g.tn (ln (r:=r)))) v.input.Tn
  exact n (by rw [←b,h,map_zero])
theorem bd (i : Fin 2) : (l.p.B i).natDegree≤100861 := by
  by_cases n : l.p.B i=0
  · simp [n]
  have a := l.p.degree_B g i n
  have b := g.td
  omega
theorem ratio (z : K) {D : KerD45Data} {σ : KerD45Syzygy D} (v : GRecord47 σ)
    (a : planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
    (b : planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
    l.p.aa z*v.B.den=l.p.bb z*v.A.secondG v.B := by
  apply IsFractionRing.injective K[X] RatK
  rw [map_mul,map_mul,a,b]
  have er := v.data.R_eq
  have et := v.data.T_eq
  change planeMap (g.t*r.l)*v.R*planeMap v.B.den =
      planeMap (g.t*r.l)*v.T*planeMap (v.A.secondG v.B)
  linear_combination planeMap (g.t*r.l)*planeMap v.B.den*er-
    planeMap (g.t*r.l)*planeMap (v.A.secondG v.B)*et

theorem basis (z : K) (hz : z∈S) {D : KerD45Data} {σ : KerD45Syzygy D} (v : GRecord47 σ)
    (a : planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
    (b : planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
    ∃m : Fin 2→ K[X], (∀i,l.p.A i=v.A.secondG v.B*m i) ∧
      (∀i,l.p.B i=v.B.den*m i) ∧ (∀i,(m i).natDegree≤100861) := by
  let G := v.A.secondG v.B
  let e := v.B.den
  have eq := l.ratio z v a b
  have eqi (i : Fin 2) : l.p.A i*e=l.p.B i*G := by
    have H : l.p.A i*l.p.bb z=l.p.B i*l.p.aa z := by
      unfold Parts.aa Parts.bb part
      linear_combination l.p.pair_AB g i 0+C (z^q)*l.p.pair_AB g i 1
    apply mul_right_cancel₀ (l.bbn z hz)
    change l.p.aa z*e=l.p.bb z*G at eq
    linear_combination e*H+l.p.B i*eq
  have dv (i : Fin 2) : e∣l.p.B i := by
    apply (v.A.second_G_reduced v.B).symm.dvd_of_dvd_mul_right
    exact ⟨l.p.A i,by rw [←eqi,mul_comm]⟩
  choose m hm using dv
  refine ⟨m,?_,hm,?_⟩
  · intro i
    apply mul_right_cancel₀ v.B.den_ne
    rw [eqi,hm]
    unfold e G
    ring
  · intro i
    by_cases h : m i=0
    · simp [h]
    have d := l.bd i
    rw [hm,natDegree_mul v.B.den_ne h] at d
    omega
end Prepared
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGReady47

-- Source unit FourthGFrame47.lean
section UnitOfFourthGFrame47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
open AlphaTerminalLog6430
namespace Square
variable {s} {g : s.Square} {r : f.Rich} (l : g.Prepared r)

def peak49 (f:Family47 S q) : ℕ := S.sup fun z => (f.a z).natDegree-(denominator (f.a z)).natDegree
structure Frame where
  G : K[X]
  e : K[X]
  m : Fin 2 → K[X]
  mdeg : ∀ i,(m i).natDegree≤100861
  ac : ∀ i,l.p.A i=G*m i
  bc : ∀ i,l.p.B i=e*m i
  gn : G≠0
  en : e≠0
  gd : G.natDegree=524288+e.natDegree
  yn : G^4+Ndom*e^4≠0
  volume : ∃ z∈S, 3*(G^4+Ndom*e^4).natDegree+1048576+
    2*(part m (C (z^q))).natDegree ≤ 56000+2*g.t.natDegree ∧
    3*peak49 f+6*(G^4+Ndom*e^4).natDegree+4194304+
    8*(part m (C (z^q))).natDegree ≤ 175000+8*g.t.natDegree

namespace Frame
variable {l} (j : Frame l)
def ys := j.G^4+Ndom*j.e^4
def mz (z : K) := part j.m (C (z^q))
theorem az (z : K) : l.p.aa z=j.G*j.mz z := by
  unfold Parts.aa mz part
  rw [j.ac,j.ac];ring
theorem bz (z : K) : l.p.bb z=j.e*j.mz z := by
  unfold Parts.bb mz part
  rw [j.bc,j.bc];ring
theorem mz_ne (z : K) (hz : z∈S) : j.mz z≠0 := by
  intro n
  exact l.bbn z hz (by rw [j.bz,n,mul_zero])
theorem mz_deg (z : K) : (j.mz z).natDegree≤100861 := by
  simpa only [mz,pow_one] using part_deg j.mdeg (z^q) 1
theorem mw (z : K) :
    r.l*s.wz z=j.ys*(j.mz z)^4 := by
  rw [l.p.split_w,j.az,j.bz,ys,mul_pow,mul_pow];ring
theorem ed (hs : S.Nonempty) : j.e.natDegree≤100861 := by
  obtain ⟨z,hz⟩ := hs
  have b : (l.p.bb z).natDegree≤100861 := by
    simpa only [Parts.bb,pow_one] using part_deg l.bd (z^q) 1
  rw [j.bz,natDegree_mul j.en (j.mz_ne z hz)] at b
  omega
theorem ybound : j.ys.natDegree≤113712 := by
  obtain ⟨_,_,cap,_⟩ := j.volume
  have td := g.td
  unfold ys
  omega
theorem rescale (z : K) (hz : z∈S) {D : KerD45Data} {σ : KerD45Syzygy D} (v : GRecord47 σ)
    (a : planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)
    (b : planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
    ∃P : K[X], P≠0 ∧ j.G=v.A.secondG v.B*P ∧ j.e=v.B.den*P ∧
        planeMap (P*j.mz z)=planeMap (g.t*r.l)*v.data.direction := by
  have rel := l.ratio z v a b
  rw [j.az,j.bz,mul_right_comm,mul_right_comm j.e] at rel
  have n := j.mz_ne z hz
  have eq := mul_right_cancel₀ n rel
  have dv : v.B.den∣j.e := by
    apply (v.A.second_G_reduced v.B).symm.dvd_of_dvd_mul_right
    exact ⟨j.G,by rw [←eq,mul_comm]⟩
  obtain ⟨P,ep⟩ := dv
  have pn : P≠0 := by intro n;exact j.en (by rw [ep,n,mul_zero])
  refine ⟨P,pn,?_,ep,?_⟩
  · rw [ep] at eq
    apply mul_right_cancel₀ v.B.den_ne
    linear_combination eq
  · rw [j.bz,ep,map_mul,map_mul] at b
    have e := v.data.T_eq
    rw [map_mul]
    apply mul_left_cancel₀ (plane_ne v.B.den_ne)
    linear_combination b + planeMap (g.t*r.l)*e
end Frame
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGFrame47

-- Source unit FourthGCenter47.lean
section UnitOfFourthGCenter47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

open AlphaTerminalLog6430
namespace Square
variable {s} {g : s.Square} {r : f.Rich} (l : g.Prepared r)

private theorem den49_le {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
    (denominator a).natDegree≤ a.natDegree:=by
  let h:=EuclideanDomain.gcd a a.derivative
  have dvd : h∣a:=EuclideanDomain.gcd_dvd_left _ _
  have he : h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
  exact natDegree_le_of_dvd ⟨h,by rw [mul_comm];exact he.symm⟩ an
theorem frame (hs : S.Nonempty) : Nonempty (Frame l) := by
  obtain ⟨z,hz,sup⟩ := Finset.exists_mem_eq_sup S hs (fun z=>(f.a z).natDegree-(denominator (f.a z)).natDegree)
  obtain ⟨D,σ,v,ae,_,_,ld,a,b⟩ := l.rows z hz
  obtain ⟨m,ma,mb,md⟩ := l.basis z hz v a b
  let G := v.A.secondG v.B
  let e := v.B.den
  let t := part m (C (z^q))
  have gn : G≠0 := v.data.secondG_ne
  have en : e≠0 := v.B.den_ne
  have gd : G.natDegree=524288+e.natDegree :=
    (v.A.second_G_degree v.B v.input.bn v.input.width).2
  have aa : l.p.aa z=G*t := by unfold Parts.aa t part; rw [ma,ma]; unfold G;ring
  have bb : l.p.bb z=e*t := by unfold Parts.bb t part; rw [mb,mb]; unfold e;ring
  have tn : t≠0 := by intro h; exact l.bbn z hz (by rw [bb,h,mul_zero])
  have ye : G^4+Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e := by
    have d : Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e+G^4 := v.B.locator
    rw [d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have cy := pow_ne_zero 4 (C_ne_zero.mpr v.A.gamma_ne)
  have yn := (alphaY_separable (c:=C v.A.eta) v.B.coprime).ne_zero
  have nt : G^4+Ndom*e^4 ≠ 0 := by rw [ye];exact mul_ne_zero cy yn
  refine ⟨⟨G,e,m,md,ma,mb,gn,en,gd,nt,z,hz,?_⟩⟩
  have deg := congrArg spatialDegree a
  have ln := Prepared.ln (r:=r)
  rw [spatialDegree_mul (plane_ne (mul_ne_zero g.tn ln)) v.data.R_ne,
      spatialDegree_algebraMap,spatialDegree_algebraMap,aa,natDegree_mul gn tn,
      natDegree_mul g.tn ln,gd,ld] at deg
  rw [ye,natDegree_mul cy yn,natDegree_pow,natDegree_C]
  have v0 := v.volume
  have v1 := v.joint
  have dd:=den49_le (D.gj 2) D.g2_ne_zero
  have top : peak49 f=(D.gj 2).natDegree-(denominator (D.gj 2)).natDegree:= by
    exact sup.trans (congrArg (fun a:K[X]=>a.natDegree-(denominator a).natDegree) ae)
  rw [top]
  unfold t at deg
  unfold e at deg
  clear * - v0 v1 deg dd
  constructor <;> omega
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGCenter47

-- Source unit FourthGLift47.lean
section UnitOfFourthGLift47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def lift47 : K[X] →+* EL := (extend (algebraMap K L)).comp planeMap

theorem lift47_inj : Function.Injective lift47 :=
  (ext).injective.comp (IsFractionRing.injective K[X] E)
theorem lift47_ne {p : K[X]} (pn : p≠0) : lift47 p≠0 := by
  intro t
  exact pn (lift47_inj (t.trans (map_zero lift47).symm))

theorem lift47_degree (p : K[X]) (pn : p≠0) :
    spatialDegree (lift47 p)=(p.natDegree:ℤ) := by
  change spatialDegree (ext (planeMap p))=_
  rw [spatialDegree_extend _ _ (plane_ne pn),spatialDegree_algebraMap]

theorem lift47_ord (x : L) (p : K[X]) :
    ord x (lift47 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ) := by
  change ord x (ext (planeMap p))=_
  rw [extend_algebraMap,ord_algebraMap]

theorem Profit47.mult {P : EL} {F G : K[X]} (p : Profit47 F P)
    (fn : F≠0) (gn : G≠0) : Profit47 (F*G) P := by
  refine ⟨p.1,?_⟩
  intro n
  obtain ⟨A,h⟩ := p.2 n
  refine ⟨A,fun S hs => (h S hs).trans_le (Finset.sum_le_sum ?_)⟩
  intro x _
  unfold score47
  have a : ord x (lift47 (F*G))=0 → ord x (lift47 F)=0 := by
    rw [map_mul,ord_mul x (lift47_ne fn) (lift47_ne gn),lift47_ord,lift47_ord]
    omega
  change (if ord x (lift47 F)=0 then _ else _) ≤ (if ord x (lift47 (F*G))=0 then _ else _)
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_left _ _)
  · exact (h1 (a h3)).elim
  · exact le_rfl

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGLift47

-- Source unit FourthParamSelect47.lean
section UnitOfFourthParamSelect47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

def roots47 (p : K[X]) : Finset L₀ := (p.map ι₀).roots.toFinset

theorem roots47_count (p : K[X]) : (roots47 p).card≤ p.natDegree := by
  apply (Multiset.toFinset_card_le _).trans
  exact (card_roots' _).trans (natDegree_map ι₀).le

namespace Param47
variable {u : K→ K[X]} {i : ℕ} {T : Finset K}

theorem select_nonzero (hu : Param47 S i u) (sub : T⊆S) (n : ∃z∈S,u z≠0) :
    ∃ U⊆T, T.card≤ U.card+i ∧ ∀z∈U,u z≠0 := by
  let V := T.filter (fun z => u z=0)
  have bd : V.card≤ i := by
    by_contra! h
    obtain ⟨z,hz,nz⟩ := n
    have vs : V⊆S := (Finset.filter_subset _ _).trans sub
    apply nz
    rw [hu.interpolate vs h z hz]
    exact Finset.sum_eq_zero fun w hw => by rw [(Finset.mem_filter.mp hw).2,mul_zero]
  refine ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
       (Nat.add_le_add_left bd _),?_⟩
  intro z hz n0
  exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,n0⟩)

theorem select_degree (hu : Param47 S i u) (sub : T⊆S) (ne : T.Nonempty) :
    ∃ U⊆T, T.card≤ U.card+i ∧ ∀z∈U,∀w∈U,(u z).natDegree=(u w).natDegree := by
  obtain ⟨z,hz,mx⟩ := Finset.exists_max_image T (fun z => (u z).natDegree) ne
  let V := T.filter (fun w => (u w).natDegree<(u z).natDegree)
  have bd : V.card≤ i := by
    by_contra! h
    have vs : V⊆S := (Finset.filter_subset _ _).trans sub
    have k : (u z).natDegree≤(u z).natDegree-1 := by
      conv_lhs => rw [hu.interpolate vs h z (sub hz)]
      apply natDegree_sum_le_of_forall_le
      intro w hw
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      exact Nat.le_sub_one_of_lt (Finset.mem_filter.mp hw).2
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) h)
    have := (Finset.mem_filter.mp hw).2
    omega
  have eq (w : K) (hw : w∈T\V) : (u w).natDegree=(u z).natDegree := by
    obtain ⟨hw,n⟩ := Finset.mem_sdiff.mp hw
    exact le_antisymm (mx w hw) (le_of_not_gt fun t=>n (Finset.mem_filter.mpr ⟨hw,t⟩))
  exact ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
     (Nat.add_le_add_left bd _),fun w hw t ht => (eq w hw).trans (eq t ht).symm⟩

theorem select_roots (hu : Param47 S i u) (sub : T⊆S) (ne : T.Nonempty)
    (n : ∀z∈T,u z≠0) (p : K[X]) :
    ∃ U⊆T, T.card≤ U.card+p.natDegree*i ∧ ∀z∈U,∀w∈U,∀x∈roots47 p,
      rootMultiplicity x ((u z).map ι₀)=rootMultiplicity x ((u w).map ι₀) := by
  let d (x : L₀) (z : K) := rootMultiplicity x ((u z).map ι₀)
  choose h hmem hmin using fun x : L₀ => Finset.exists_min_image T (d x) ne
  let V (x : L₀) := T.filter fun z => d x (h x) < d x z
  have bd (x : L₀) : (V x).card≤ i := by
    by_contra! m
    have vs : V x⊆S := (Finset.filter_subset _ _).trans sub
    have k : d x (h x)+1≤ d x (h x) := by
      apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
      conv_rhs => rw [hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
      apply Finset.dvd_sum
      intro z hz
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
        (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
    omega
  let A := (roots47 p).biUnion V
  have cap : A.card≤ p.natDegree*i := by
    apply Finset.card_biUnion_le.trans
    have b := Finset.sum_le_card_nsmul (roots47 p) (fun x=>(V x).card) i (fun x _ => bd x)
    exact b.trans (Nat.mul_le_mul_right _ (roots47_count p))
  have eq (w : K) (hw : w∈T\A) (x : L₀) (hx : x∈roots47 p) : d x w=d x (h x) := by
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
  exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩
end Param47

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthParamSelect47

-- Source unit FourthGQuot47.lean
section UnitOfFourthGQuot47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g : s.Square} {r : f.Rich} {l : g.Prepared r} (j : Frame l)
def num (z : K) := qnum47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z : K) := qden47 (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z : K) : EL := AlphaTerminalLog6430.lift47 (j.num z)/AlphaTerminalLog6430.lift47 (j.den z)

theorem weight (z : K) (hz : z∈S) :
    j.den z≠0 ∧ Profit47 j.G (j.pi z) ∧ ∃v : RatK,planeMap (j.num z)=v^4*planeMap (j.den z) := by
  obtain ⟨D,σ,v,ha,hb,_,_,a,b⟩ := l.rows z hz
  obtain ⟨P,pn,g0,e0,pm⟩ := j.rescale z hz v a b
  have wh := qnum47_weight v.data v.input pn g0 e0 r.hl g.tn pm
  rw [←ha,←hb] at wh
  have dn : j.den z≠0 := wh.1
  have pe : j.pi z=(rho v.data)^4 :=
    (div_eq_iff (lift47_ne dn)).mpr wh.2
  refine ⟨dn,?_,?_⟩
  · rw [pe,g0]
    exact (g_score47 v.data v.input v.variation).mult v.data.secondG_ne pn
  · have eq := wh.2
    rw [rho_native47,←map_pow,←map_mul] at eq
    exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩

theorem num_ne (z : K) (hz : z∈S) : j.num z≠0 := by
  intro t
  exact (j.weight z hz).2.1.1 (by rw [pi,t,map_zero,zero_div])

theorem den_ne (z : K) (hz : z∈S) : j.den z≠0 := (j.weight z hz).1

theorem param (h : f.GHard47) (hq : q=1∨q=2) :
    Param47 S 344 j.num ∧ Param47 S 344 j.den := by
  have a := h.1
  have b := h.2.1
  have m : Param47 S q j.mz := by
    have d := (Param47.const (S:=S) (j.m 0)).add
        ((Param47.scalar q).mul (Param47.const (j.m 1)))
    rw [Nat.add_zero,Nat.zero_max] at d
    exact d
  have dx := (a.mul b).deriv
  have d := (((Param47.const (j.e^4)).mul dx).mul (Param47.const (Ndom^2))).add
       ((Param47.const (j.G^4)).mul ((a.mul b).mul (Param47.const Ndom)).deriv)
  have dn := (d.pow 2).mul (Param47.const (g.t^4))
  have nw := ((((Param47.const ((C (Ndom.coeff 1))^2)).mul (a.pow 4)).mul
      (Param47.const (j.G^8))).mul (Param47.const (f.H^4))).mul (m.pow 4)
  have nr := ((dx.mul d).mul (Param47.const (Ndom^2))).mul (Param47.const (g.t^4))
  have nn := (Param47.const (j.e^4)).mul (nw.add nr)
  exact ⟨nn.mono (by omega),dn.mono (by decide)⟩

end Square.Frame

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthGQuot47
