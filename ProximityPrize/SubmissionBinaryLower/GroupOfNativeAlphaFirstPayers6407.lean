import ProximityPrize.SubmissionBinaryLower.NativeAlphaTower6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407

-- Source unit NativeAlphaAssembly6407.lean
section UnitOfNativeAlphaAssembly6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4NonK B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nsq_inj {u v : E} (h : u^2=v^2) : u=v :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (CharTwo.neg_eq _))

private theorem nz (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  fun h => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))

private theorem coefficient_of_constant_derivative {F : Type*} [Field F] (M : F[X]) (c : F)
    (h : M.derivative=C c) : M.coeff 1=c := by
  have e := congrArg (fun P : F[X] => P.coeff 0) h
  simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e

attribute [local irreducible] Ndom

structure NativeAlphaData {D : KerD45Data} (s : KerD45Syzygy D) (p q : K[X]) (R T : E) where
  gamma : K
  eta : K
  nu : K[X]
  gamma_ne : gamma≠0
  gamma_eq : gamma^4=Ndom.coeff 1
  loc : Ndom=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
  layer : AlphaLayer (C eta) (C gamma) nu Ndom (nativeBetaCoefficient D) (planeMap q)
  line : planeValue s=planeMap p/planeMap q+
    (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q
  nextOdd_ne : rationalOdd layer.next≠0

theorem native_first_alpha {D : KerD45Data} (s : KerD45Syzygy D) (p q : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (on : rationalOdd (nativeBetaCoefficient D)≠0)
    (flat : nativeDifferentiatedProduct D q=0) (qd : q.derivative≠0)
    (R T : E) (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    Nonempty (NativeAlphaData s p q R T) := by
  obtain ⟨gamma,gamma4,polar⟩ := native_normalized_plane_fourth s p q p2 q2 R T normal
  obtain ⟨c0,c1,ν,c0n,mform,_,_,mn,md,_,_,_⟩ := Ndom_decomp
  have c0eq : Ndom.coeff 1=c0 := coefficient_of_constant_derivative Ndom c0 md
  have g4 := gamma4.trans c0eq
  have gn : gamma≠0 := fun h => c0n (by rw [←g4,h,zero_pow (by decide)])
  let η := (frobeniusEquiv K 2).symm (c1/c0)
  have η2 : η^2=c1/c0 := frobeniusEquiv_symm_pow_p _ _ _
  have cx : gamma^4*η^2=c1 := by rw [g4,η2,mul_comm,div_mul_cancel₀ _ c0n]
  have loc : Ndom=ν^4+(C gamma)^4*(X+(C η)^2*X^2) := by
    have cross : C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2 := by
      rw [←mul_assoc,←C_mul,cx]
    rw [mform,←C_pow,←C_pow,mul_add,cross,g4]
    ring
  have ab : planeMap Ndom*nativeBetaCoefficient D=planeMap (D.gj 2*D.gj 1) := by
    unfold nativeBetaCoefficient
    rw [mul_comm,div_mul_cancel₀ _ (nz _ mn)]
  have wr : planeMap q=rationalOdd (planeMap Ndom*nativeBetaCoefficient D) := by
    apply nsq_inj
    change (planeMap q)^2=rationalDerivative (planeMap Ndom*nativeBetaCoefficient D)
    rw [ab,rationalDerivative_algebraMap,←q2,map_pow]
  have qform := wr.trans (alpha_locator_odd loc (nativeBetaCoefficient D))
  obtain ⟨L⟩ := alpha_layer (nativeBetaCoefficient D) (planeMap q) (C_ne_zero.mpr gn) loc on qform flat
  have qn : planeMap q≠0 := nz _ (fun h => qd (by rw [h,derivative_zero]))
  have qdn : rationalDerivative (planeMap q)≠0 := by
    rw [rationalDerivative_algebraMap]
    exact nz _ qd
  have line : planeValue s=planeMap p/planeMap q+
      (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q := by
    rw [←add_div]
    apply (eq_div_iff qn).mpr
    linear_combination polar-(planeMap p)*CharTwo.two_eq_zero (R:=E)
  exact ⟨⟨gamma,η,ν,gn,gamma4,loc,L,line,alpha_next_odd_ne L qdn⟩⟩


namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

noncomputable def G (A : NativeAlphaData s p q R T) : K[X] :=
  alphaG (C A.gamma) A.nu A.layer.num A.layer.den

noncomputable def «Y» (A : NativeAlphaData s p q R T) : K[X] :=
  alphaY (C A.eta) A.layer.num A.layer.den

noncomputable def P (A : NativeAlphaData s p q R T) : E :=
  rationalOdd (A.layer.next*planeMap A.Y)

noncomputable def Q (A : NativeAlphaData s p q R T) : E :=
  rationalOdd (planeMap Ndom*A.layer.next)

noncomputable def discriminant (A : NativeAlphaData s p q R T) : E :=
  let U := rationalOdd A.layer.next
  rationalOdd ((rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*U)*U)

noncomputable def phi (A : NativeAlphaData s p q R T) : E :=
  planeMap A.layer.den*R+planeMap A.G*T

theorem P_ne_of_discriminant_ne (A : NativeAlphaData s p q R T) (h : A.discriminant≠0) :
    A.P≠0 := fun z => h (discriminant_zero_of_cross_zero _ _ _ A.layer.den_ne _ z)

theorem plane_equations (A : NativeAlphaData s p q R T) (qn : q≠0) :
    let a := planeMap (D.gj 2)
    let b := planeMap (D.gj 1)
    let v := planeValue s
    let v₀ := planeMap p/planeMap q
    rationalOdd (b*v)=rationalOdd (b*v₀)+planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P ∧
    rationalOdd (a*v)=rationalOdd (a*v₀)+planeMap (C A.gamma)*a*R/(A.layer.next*planeMap A.G)*A.Q := by
  have Mne : Ndom≠0 := by
    obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩ := Ndom_decomp
    exact hn
  have ab : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D := by
    unfold nativeBetaCoefficient
    rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mne),map_mul]
  exact alpha_plane_odd A.layer _ _ _ _ R ab (nz _ qn) A.line

theorem shifted_eq (A : NativeAlphaData s p q R T) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    nativeShiftedQuotient s q r=A.layer.next*A.phi^2 := by
  obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩ := Ndom_decomp
  have comp := (native_general_companion s p q r p2 q2 r2 R T normal).1
  unfold nativeShiftedQuotient
  rw [add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))]
  rw [phi,add_pow_char _ _ 2]
  have qeq : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
  linear_combination R^2*A.layer.odd_eq+T^2*qeq

/-- The actual second layer after vanishing of the first discriminant. -/
theorem second_layer (A : NativeAlphaData s p q R T) (flat : A.discriminant=0) :
    ∃ B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
      A.P=B.next*(planeMap (A.layer.num*B.den+B.num*A.layer.den))^2 ∧
      Squarefree (alphaY (C A.eta) B.num B.den) := by
  obtain ⟨B⟩ := alpha_second A.layer (C_ne_zero.mpr A.gamma_ne) A.loc A.nextOdd_ne flat
  exact ⟨B,alpha_second_cross A.layer B,alphaY_squarefree B.coprime⟩

end NativeAlphaData

/-- Native algebraic alternatives before the place-by-place bounds.
The vanishing branch comes with reduced coordinates, rather than a
formal square test. -/
theorem native_alpha_discriminant_split {D : KerD45Data} (s : KerD45Syzygy D) (p q : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (on : rationalOdd (nativeBetaCoefficient D)≠0)
    (flat : nativeDifferentiatedProduct D q=0) (qd : q.derivative≠0)
    (R T : E) (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    ∃ A : NativeAlphaData s p q R T,
      Squarefree A.Y ∧
      ((A.discriminant≠0 ∧ A.P≠0) ∨
        ∃ B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
          A.discriminant=0 ∧
          (let W := A.layer.num*B.den+B.num*A.layer.den
           let gg := alphaG (C A.gamma) A.nu B.num B.den
           let Y₁ := alphaY (C A.eta) B.num B.den
           let Φz := planeMap B.den*R+planeMap gg*T
           A.P=B.next*(planeMap W)^2 ∧ Squarefree Y₁ ∧
             Φz^4+(planeMap (C A.gamma))^4*planeMap Y₁*T^4=
               (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))) := by
  obtain ⟨A⟩ := native_first_alpha s p q p2 q2 on flat qd R T normal
  refine ⟨A,alphaY_squarefree A.layer.coprime,?_⟩
  by_cases hz : A.discriminant=0
  · obtain ⟨B,Peq,Ysf⟩ := A.second_layer hz
    exact Or.inr ⟨B,hz,Peq,Ysf,alpha_phi_fourth B.locator R T⟩
  · exact Or.inl ⟨hz,A.P_ne_of_discriminant_ne hz⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaAssembly6407

-- Source unit NativeAlphaFirstPayers6407.lean
section UnitOfNativeAlphaFirstPayers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100

section Generic

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)

theorem alpha_odd_zero_of_flat {u : E} (h : rationalDerivative u=0) : rationalOdd u=0 := by
  by_contra z
  exact pow_ne_zero 2 z h

theorem alpha_odd_order_of_lower (x : F) (u : E) (n : ℤ) (h : n≤ ord x u)
    (hn : rationalOdd u≠0) : n/2≤ ord x (rationalOdd u) := by
  have dn : rationalDerivative u≠0 := pow_ne_zero _ hn
  have un : u≠0 := fun z => dn (by rw [z,general_derivative_zero])
  have e := rational_derivative_lower_of_bound x un dn n h
  change n-n%2≤ ord x ((rationalOdd u)^2) at e
  rw [ord_pow x hn] at e
  change n-n%2≤2*ord x (rationalOdd u) at e
  omega

theorem alpha_odd_order_regular (x : F) (u : E) (n : ℤ) (h : u=0 ∨ n≤ ord x u) :
    rationalOdd u=0 ∨ n/2≤ ord x (rationalOdd u) := by
  by_cases zn : rationalOdd u=0
  · exact Or.inl zn
  have un : u≠0 := fun z => zn (alpha_odd_zero_of_flat (by rw [z,general_derivative_zero]))
  exact Or.inr (alpha_odd_order_of_lower x u n (h.resolve_left un) zn)

private theorem alpha_coefficient_times_square (x : F) (u v : E) (n : ℤ)
    (h : n≤ ord x u) (v0 : 0≤ ord x v) :
    u*v^2=0 ∨ n≤ ord x (u*v^2) := by
  by_cases un : u=0
  · exact Or.inl (by rw [un,zero_mul])
  by_cases vn : v=0
  · exact Or.inl (by rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  rw [ord_mul x un (pow_ne_zero _ vn),ord_pow x vn]
  exact Or.inr (by omega)

/-- The first determinant is controlled by the odd parts of UP and UQ
and, at a zero of yd, by the odd part of VP. -/
theorem alpha_payer_local_orders (x : F) {f V P Q C yn yd nu gamma eta : E}
    (fN : f≠0) (Cn : C≠0) (gn : gamma≠0)
    (g0 : ord x gamma=0) (eta0 : 0≤ ord x eta)
    (ny : 0≤ ord x yn) (dy : 0≤ ord x yd) (vnu : 0≤ ord x nu)
    (ynYd : (yd≠0 ∧ ord x yd=0) ∨ (yn≠0 ∧ ord x yn=0))
    (Veq : V=rationalEven f+eta*ι (Polynomial.X:F[X])*rationalOdd f)
    (Peq : P=rationalOdd f*yn^2+V*yd^2) (Qeq : Q=gamma^2*V+nu^2*rationalOdd f)
    (Ceq : C=rationalOdd (V*rationalOdd f)) :
    P≠0 ∧ Q≠0 ∧
    let d := ord x f/2
    d≤ ord x P ∧ d≤ ord x Q ∧
    d+(ord x P-d)/2≤ ord x C ∧ d+(ord x Q-d)/2≤ ord x C := by
  let U := rationalOdd f
  let ev := rationalEven f
  let d := ord x f/2
  have un : U≠0 := fun z => Cn (by
    rw [Ceq,show rationalOdd f=0 from z,mul_zero]
    exact alpha_odd_zero_of_flat general_derivative_zero)
  have vn : V≠0 := fun z => Cn (by rw [Ceq,z,zero_mul]; exact alpha_odd_zero_of_flat general_derivative_zero)
  have hu : d≤ ord x U := alpha_odd_order_of_lower x f (ord x f) le_rfl un
  have xx : 0≤ ord x (ι (Polynomial.X:F[X])) := by rw [ord_algebraMap]; positivity
  have exn : ι (Polynomial.X:F[X])≠0 := fun e => X_ne_zero
    ((IsFractionRing.injective F[X] E) (by simpa using e))
  have vex : ev=0 ∨ d≤ ord x ev := by
    by_cases en : ev=0
    · exact Or.inl en
    have decomp : f=ev^2+ι (Polynomial.X:F[X])*U^2 := rational_even_add_odd f
    have t : ev^2=f+ι (Polynomial.X:F[X])*U^2 := by
      rw [decomp,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have k : 2*d≤ ord x f := by unfold d; omega
    have n : 2*d≤ ord x (ι (Polynomial.X:F[X])*U^2) := by
      rw [ord_mul x exn (pow_ne_zero _ un),ord_pow x un]
      omega
    have l := general_ord_add_lower x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n)
    rw [min_self,←t,ord_pow x en] at l
    exact Or.inr (by omega)
  have hv : d≤ ord x V := by
    have h : eta*ι (Polynomial.X:F[X])*U=0 ∨ d≤ ord x (eta*ι (Polynomial.X:F[X])*U) := by
      by_cases etan : eta=0
      · exact Or.inl (by rw [etan,zero_mul,zero_mul])
      rw [ord_mul x (mul_ne_zero etan exn) un,ord_mul x etan exn]
      exact Or.inr (by omega)
    change V=ev+eta*ι (Polynomial.X:F[X])*U at Veq
    have l := general_ord_add_lower x (Veq ▸ vn) vex h
    rwa [min_self,←Veq] at l
  have pU : rationalOdd (U*P)=yd*C := by
    rw [Peq,show U*(rationalOdd f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),zero_add,←Ceq]
  have pV : rationalOdd (V*P)=yn*C := by
    rw [Peq,show V*(rationalOdd f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
  have qU : rationalOdd (U*Q)=gamma*C := by
    rw [Qeq,show U*(gamma^2*V+nu^2*rationalOdd f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
  have odd0 : rationalOdd (0:E)=0 := alpha_odd_zero_of_flat general_derivative_zero
  have pn : P≠0 := by
    intro z
    rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
    · rw [z,mul_zero,odd0] at pU
      exact mul_ne_zero yn Cn pU.symm
    · rw [z,mul_zero,odd0] at pV
      exact mul_ne_zero yn Cn pV.symm
  have qn : Q≠0 := by
    intro z
    rw [z,mul_zero,odd0] at qU
    exact mul_ne_zero gn Cn qU.symm
  have pBound : d≤ ord x P := by
    change P=U*yn^2+V*yd^2 at Peq
    have a := general_ord_add_lower x (Peq ▸ pn)
      (alpha_coefficient_times_square x U yn d hu ny) (alpha_coefficient_times_square x V yd d hv dy)
    rwa [min_self,←Peq] at a
  have qBound : d≤ ord x Q := by
    have eq : Q=V*gamma^2+U*nu^2 := by rw [Qeq]; dsimp only [U]; ring
    have a := general_ord_add_lower x (eq ▸ qn)
      (alpha_coefficient_times_square x V gamma d hv (by omega))
      (alpha_coefficient_times_square x U nu d hu vnu)
    rwa [min_self,←eq] at a
  have cP : d+(ord x P-d)/2≤ ord x C := by
    rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
    · have cN : rationalOdd (U*P)≠0 := pU.symm ▸ mul_ne_zero yn Cn
      have c := alpha_odd_order_of_lower x (U*P) (d+ord x P) (by rw [ord_mul x un pn]; omega) cN
      rw [pU,ord_mul x yn Cn,yo,zero_add] at c
      omega
    · have cN : rationalOdd (V*P)≠0 := pV.symm ▸ mul_ne_zero yn Cn
      have c := alpha_odd_order_of_lower x (V*P) (d+ord x P) (by rw [ord_mul x vn pn]; omega) cN
      rw [pV,ord_mul x yn Cn,yo,zero_add] at c
      omega
  have cQ : d+(ord x Q-d)/2≤ ord x C := by
    have cN : rationalOdd (U*Q)≠0 := qU.symm ▸ mul_ne_zero gn Cn
    have c := alpha_odd_order_of_lower x (U*Q) (d+ord x Q) (by rw [ord_mul x un qn]; omega) cN
    rw [qU,ord_mul x gn Cn,g0,zero_add] at c
    omega
  exact ⟨pn,qn,pBound,qBound,cP,cQ⟩

end Generic

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaFirstPayers6407
