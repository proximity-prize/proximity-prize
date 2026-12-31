import ProximityPrize.SubmissionLower.QuadReliefGrade
import ProximityPrize.SubmissionLower.QuadFineAcross
import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import ProximityPrize.SubmissionLower.Arc010
import ProximityPrize.SubmissionLower.QuadPoleCancel
import ProximityPrize.SubmissionLower.QuadCubicRat
import ProximityPrize.SubmissionLower.QuadFinePack
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import ProximityPrize.SubmissionLower.QuadArrowRow
import ProximityPrize.SubmissionLower.QuadDualPencil
import ProximityPrize.SubmissionLower.QuadQuarticFinish
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadArrowGather
import ProximityPrize.SubmissionLower.QuadHarmonic
import Mathlib.Algebra.BigOperators.Field
import ProximityPrize.SubmissionLower.QuadEulerGrid
import ProximityPrize.SubmissionLower.QuadFirstCount
import ProximityPrize.SubmissionLower.RegularPoint
import ProximityPrize.SubmissionLower.Bivariate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import ProximityPrize.SubmissionLower.QuadStrong
import ProximityPrize.SubmissionLower.QuadCompress
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Squarefree.Basic
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import ProximityPrize.SubmissionLower.QuadScalarSame
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open FormalFlow MvPolynomial
variable {k : Type} [Field k]
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
def emit (z : k) : Form k →+* Law :=
  eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,«X» 0,«X» 1,C (Polynomial.C z)]

def level : Form k →+* Law :=
  eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,«X» 0,0,0]

def write : Polynomial (Form k) →+* Law :=
  Polynomial.eval₂RingHom level («X» 1)

def read : Law →+* Polynomial (Form k) :=
  eval₂Hom (Polynomial.C.comp (Polynomial.eval₂RingHom C («X» 0)))
    ![Polynomial.C («X» 1),Polynomial.X,0,0]

theorem write_C (c : Form k) : write (Polynomial.C c)=level c :=
  Polynomial.eval₂_C .. 

theorem write_pack (A : Form k) : write (pack 3 A)=emit 0 A := by
  suffices write.comp (pack 3 : Form k →+* _) = emit 0 from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [pack,write,level,emit]
  intro i
  fin_cases i <;> simp [pack,write,level,emit]

theorem read_emit (z : k) (A : Form k) : read (emit z A)=pack 3 (Label.fixed z A) := by
  suffices read.comp (emit z)=(pack 3).comp (Label.fixed z) from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [pack,Label.fixed,read,emit]
  intro i
  fin_cases i <;> simp [pack,Label.fixed,read,emit]

theorem pack_back (A : Form k) : (pack 3 A).eval («X» 2)=A := by
  suffices (Polynomial.evalRingHom («X» 2)).comp (pack 3 : Form k →+* _) = RingHom.id _ from
    DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a;simp [pack]
  intro i;fin_cases i <;> simp [pack]

theorem pack_injective : Function.Injective (pack 3 : Form k →+* _) :=
  Function.LeftInverse.injective (show Function.LeftInverse (Polynomial.eval («X» 2)) (pack 3 : Form k →+* _) from pack_back)

theorem fixed_free {F : Form k} (z : k) (hf : degreeOf 3 F=0) : Label.fixed z F=F := by
  change Label.fixed z F=RingHom.id _ F
  refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
  · ext a;simp [Label.fixed]
  fin_cases i
  · simp [Label.fixed]
  · simp [Label.fixed]
  · simp [Label.fixed]
  exact (mem_vars_iff_degreeOf_ne_zero.mp hi hf).elim


theorem emit_ne {F : Form k} {z : k} (hf : Label.fixed z F≠0) : emit z F≠0 := by
  intro hz
  apply hf
  apply pack_injective
  rw [←read_emit,hz,map_zero,map_zero]

theorem emit_degree (z : k) (A : Form k) : degreeOf 3 (emit z A)=0 := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [emit]
  | add p q hp hq =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [hp,hq];simp))
  | mul_X p i hp =>
    rw [map_mul]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    rw [hp]
    fin_cases i <;> simp [emit,degreeOf_X]

theorem level_zero (A : Form k) {i : Fin 4} (hi : i≠0) : degreeOf i (level A)=0 := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [level]
  | add p q hp hq =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [hp,hq];simp))
  | mul_X p j hp =>
    rw [map_mul]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    rw [hp]
    fin_cases j <;> simp [level,degreeOf_X,hi]

theorem read_zero (h : degreeOf 1 H=0) : (read H).natDegree=0 := by
  let u : Law →+* Form k := eval₂Hom (Polynomial.eval₂RingHom C («X» 0)) ![«X» 1,0,0,0]
  have he : read H=Polynomial.C (u H) := by
    change read H=(Polynomial.C.comp u) H
    refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
    · ext a <;> simp [read,u]
    fin_cases i
    · simp [read,u]
    · exact (mem_vars_iff_degreeOf_ne_zero.mp hi h).elim
    · simp [read,u]
    · simp [read,u]
  rw [he,Polynomial.natDegree_C]

theorem assembled (hw : weightedTotalDegree Fin.val H≤7) (he : part H 2 1=0)
    (hc : part H 3 0=0) (z : k) :
    H=emit z (part H 0 2)*«X» 3^2+(emit z (part H 1 1)*«X» 2+emit z (part H 0 1))*«X» 3+
      (emit z (part H 2 0)*«X» 2^2+emit z (part H 1 0)*«X» 2+emit z (part H 0 0)) := by
  have hr : image (emit z) («X» 2) («X» 3)=RingHom.id _ := by
    have h₀ : Polynomial.eval₂RingHom ((emit z).comp C) (emit z («X» 0))=C := by
      ext a <;> simp [emit]
    unfold image
    rw [h₀]
    ext1
    · apply RingHom.ext; intro p; simp
    · rename_i i;fin_cases i <;> simp [emit]
  have hh := expand hw (emit z) («X» 2) («X» 3)
  rw [hr,RingHom.id_apply,he,hc,map_zero,zero_mul,zero_mul,zero_add,zero_add] at hh
  exact hh

end
section
set_option linter.all false
section
open MvPolynomial
variable {k : Type} [Field k] [CharP k 2130706433] {P Q : Form k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
theorem partial_lt {i : Fin 4} (hP : 0<degreeOf i P) :
    degreeOf i (pderiv i P)<degreeOf i P := by
  apply Nat.lt_of_succ_le
  apply Nat.le_sub_one_iff_lt hP |>.mp
  apply degreeOf_le_iff.mpr
  intro e he
  have hd := mem_support_iff.mp he
  rw [coeff_pderiv] at hd
  have hm : e+Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have ha := le_degreeOf_of_mem_support i hm
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at ha
  omega

private theorem drop_label (h : degreeOf 3 P<2130706433) (hd : P∣pderiv 3 P) :
    degreeOf 3 P=0 := by
  by_contra! hn
  have hP : P≠0 := by rintro rfl;simp at hn
  have hp : 0<degreeOf 3 P := Nat.pos_of_ne_zero hn
  have hz : pderiv 3 P=0 := by
    by_contra hh
    exact (partial_lt hp).not_ge (by
      obtain ⟨R,hR⟩ := hd
      have hR' : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
      rw [hR,degreeOf_mul_eq hP hR'];omega)
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_eq_sup P.support
    (support_nonempty.mpr hP) (fun m => m 3)
  rw [←degreeOf_eq_sup] at ht
  let e := m-Finsupp.single 3 1
  have he : e+Finsupp.single 3 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm' : e 3 + 1 = m 3 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u : Fin 4 →₀ ℕ => u 3) he
  have hc : (m 3:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e => (show m 3<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hx : (pderiv 3 P).coeff e=0 := by rw [hz];rfl
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e 3).succ=m 3 by omega] at hx
  exact (mul_ne_zero (mem_support_iff.mp hm) hc) hx

theorem wronskian [Infinite k] (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433) :
    pderiv 3 P*Q-P*pderiv 3 Q≠0 := by
  obtain ⟨u,v,hv⟩ := Label.variation hpq
  have hp : P≠0 := fun h => hv (by simp [h])
  have hq : Q≠0 := fun h => hv (by simp [h])
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hu,hw,hG⟩ := extract_gcd P Q
  let G := gcd P Q
  change P=G*U at hu
  change Q=G*V at hw
  have hrel : IsRelPrime U V := gcd_isUnit_iff_isRelPrime.mp hG
  have hgn : G≠0 := left_ne_zero_of_mul (hu ▸ hp)
  have hn : U≠0 := right_ne_zero_of_mul (hu ▸ hp)
  have hn' : V≠0 := right_ne_zero_of_mul (hw ▸ hq)
  intro h
  have hx : pderiv 3 U*V=U*pderiv 3 V := by
    rw [hu,hw,pderiv_mul,pderiv_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hgn)
    linear_combination h
  have hu' : degreeOf 3 U=0 := drop_label (by rw [hu,degreeOf_mul_eq hgn hn] at h₁;omega)
    (hrel.dvd_of_dvd_mul_right ⟨_,hx⟩)
  have hw' : degreeOf 3 V=0 := drop_label (by rw [hw,degreeOf_mul_eq hgn hn'] at h₂;omega)
    (hrel.symm.dvd_of_dvd_mul_left ⟨_,hx.symm.trans (mul_comm ..)⟩)
  apply hv
  rw [hu,hw]
  simp only [map_mul,fixed_free _ hu',fixed_free _ hw']
  ring

end
section
open Polynomial
section
variable {K : Type} [Field K]
set_option maxHeartbeats 950000
def dc (d : Derivation ℤ K K) : Derivation ℤ K[X] K[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

theorem dc_coeff (d : Derivation ℤ K K) (P : K[X]) (n : ℕ) :
    (dc d P).coeff n=d (P.coeff n) := rfl

theorem dc_width (d : Derivation ℤ K K) (P : K[X]) :
    (dc d P).natDegree≤P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [dc_coeff,coeff_eq_zero_of_natDegree_lt hn,map_zero]

theorem dc_C (d : Derivation ℤ K K) (x : K) : dc d (C x)=C (d x) := by
  ext n
  rw [dc_coeff,coeff_C,coeff_C]
  split <;> simp

variable [CharP K 2130706433]
theorem two_ne : (2:K) ≠ 0 := by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
theorem four_ne : (4:K) ≠ 0 := by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp)
theorem two_poly : (2:K[X]) ≠ 0 := by
  simpa only [map_ofNat] using C_ne_zero.mpr (two_ne (K:=K))
theorem four_poly : (4:K[X]) ≠ 0 := by
  simpa only [map_ofNat] using C_ne_zero.mpr (four_ne (K:=K))

variable {d : Derivation ℤ K K} {P F : K[X]}

private theorem factor_prime (hi : Irreducible P) (hn : F≠0) (ht : F.natDegree<2130706433)
    (h : dc d F=0) (hd : P∣F) : P ∣ dc d P := by
  have hp := hi.natDegree_pos
  have bound {n : ℕ} (hx : P^n∣F) : n≤F.natDegree := by
    have ha := natDegree_le_of_dvd hx hn
    rw [natDegree_pow] at ha
    exact (Nat.le_mul_of_pos_right _ hp).trans ha
  have hf : FiniteMultiplicity P F := ⟨F.natDegree,fun e => (Nat.lt_succ_self _).not_ge (bound e)⟩
  obtain ⟨U,hU,hne⟩ := hf.exists_eq_pow_mul_and_not_dvd
  cases he : multiplicity P F with
  | zero => rw [he,pow_zero,one_mul] at hU; exact (hne (hU ▸ hd)).elim
  | succ n =>
    rw [he] at hU
    have hw : n+1≤F.natDegree := bound ⟨U,hU⟩
    have hz : ((n+1:ℕ):K)≠0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff K 2130706433]
      exact fun e => (Nat.lt_of_le_of_lt hw ht).not_ge (Nat.le_of_dvd (Nat.succ_pos _) e)
    have hz' : IsUnit ((↑(n+1:ℕ)):K[X]) := by
      rw [← map_natCast C]
      exact (isUnit_iff_ne_zero.mpr hz).map _
    rw [hU,Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.add_sub_cancel,pow_succ] at h
    have ht' : P∣U*(↑(n+1:ℕ)*dc d P) := by
      refine ⟨-dc d U,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero n hi.ne_zero)
      linear_combination h
    have h' := (hi.prime.dvd_mul.mp ht').resolve_left hne
    exact (hi.prime.dvd_mul.mp h').resolve_left (fun e => hi.not_isUnit (isUnit_of_dvd_unit e hz'))

theorem factor_fixed (hn : F≠0) (ht : F.natDegree<2130706433) (h : dc d F=0)
    (hd : P∣F) : P∣dc d P := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn (zero_dvd_iff.mp hd)).elim
  | unit u hu => exact hu.dvd
  | mul U i _ hi ih =>
    have hu := ih (dvd_trans (dvd_mul_left ..) hd)
    have hv := factor_prime hi hn ht h (dvd_trans (dvd_mul_right ..) hd)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact dvd_add (mul_dvd_mul_left _ hu) (by rw [mul_comm i U];exact mul_dvd_mul_left _ hv)

theorem dc_scale (hn : P≠0) (hd : P∣dc d P) : ∃ c : K, dc d P=C c*P := by
  obtain ⟨T,hT⟩ := hd
  have hz : T.natDegree=0 := by
    by_cases ht : T=0
    · simp [ht]
    have hw := dc_width d P
    rw [hT,natDegree_mul hn ht] at hw
    omega
  exact ⟨T.coeff 0,by rw [hT,mul_comm,←eq_C_of_natDegree_eq_zero hz]⟩

end
section
variable {K : Type} [Field K] [CharP K 2130706433]
section
variable {d : Derivation ℤ K K} {a b c V W U T M : K[X]}
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
structure Secant (d : Derivation ℤ K K) (a b V W U T M : K[X]) (r s : K) : Prop where
  left : U-T = M*(V-W)
  right : M*(U+T)=a*(V+W)+b
  nonzero : r ≠ 0
  moves : s ≠ 0
  scales : dc d M = C s*M
  ordinate : C r*U = -(M*dc d V)
  conic : C r*(M^2-a) = 2*C s*M^2

private theorem chord_disc
    (hU : U^2=a*V^2+b*V+c) (hT : T^2=a*W^2+b*W+c)
    (hl : U-T=M*(V-W)) (hr : M*(U+T)=a*(V+W)+b) :
    b^2-4*a*c=(M^2-a)*((U+T)^2-a*(V-W)^2) := by
  have hh : (U+T)^2=a*(V+W)^2+2*b*(V+W)+4*c-(M^2-a)*(V-W)^2 := by
    linear_combination 2*hU+2*hT-(U-T+M*(V-W))*hl
  linear_combination a*hh-(M*(U+T)+a*(V+W)+b)*hr

private theorem chord_tangent
    (ha : dc d a=0) (hb : dc d b=0) (hW : dc d W=0) (hT : dc d T=0)
    (hl : U-T=M*(V-W)) (hr : M*(U+T)=a*(V+W)+b) :
    2*dc d M*U=-(M^2-a)*dc d V := by
  have h₁ := congrArg (dc d) hl
  have h₂ := congrArg (dc d) hr
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,hW,hT,ha,hb,mul_zero,
    sub_zero,add_zero] at h₁ h₂
  linear_combination h₂-M*h₁+dc d M*hl

theorem secant_exists
    (ha : dc d a=0) (hb : dc d b=0) (hc : dc d c=0)
    (hV : dc d V≠0) (hW : dc d W=0) (hT : dc d T=0)
    (ha' : a.natDegree<2130706433)
    (hdisc : b^2-4*a*c≠0) (hcap : (b^2-4*a*c).natDegree<2130706433)
    (hU : U^2=a*V^2+b*V+c) (hT' : T^2=a*W^2+b*W+c)
    (hF : V-W≠0) (hp : IsCoprime (V-W) (U+T)) :
    ∃ M : K[X], ∃ r s : K, Secant d a b V W U T M r s := by
  have hprod : (U-T)*(U+T) = (V-W)*(a*(V+W)+b) := by linear_combination hU-hT'
  obtain ⟨M,hM⟩ := hp.dvd_of_dvd_mul_right ⟨_,hprod⟩
  have hl := hM.trans (mul_comm ..)
  have hr : M*(U+T)=a*(V+W)+b := by
    apply mul_left_cancel₀ hF
    rw [←mul_assoc,←hM,hprod]
  have hD := chord_disc hU hT' hl hr
  have hj : M^2-a≠0 := left_ne_zero_of_mul (hD ▸ hdisc : (M^2-a)*((U+T)^2-a*(V-W)^2)≠0)
  have ht := chord_tangent ha hb hW hT hl hr
  have hd : dc d M≠0 := by
    intro h
    rw [h,mul_zero,zero_mul] at ht
    exact mul_ne_zero (neg_ne_zero.mpr hj) hV ht.symm
  have hn : M≠0 := fun h => hd (by rw [h,map_zero])
  have hh : dc d (b^2-4*a*c)=0 := by
    simp only [pow_two,map_sub,Derivation.leibniz,smul_eq_mul,ha,hb,hc,mul_zero,add_zero,sub_zero]
    rw [show (4:K[X]) = 1+1+1+1 by ring];simp
  have hdj : dc d (M^2-a)=2*M*dc d M := by
    rw [map_sub,ha,sub_zero,pow_two,Derivation.leibniz,smul_eq_mul];ring
  obtain ⟨r,hr'⟩ := dc_scale hj (factor_fixed hdisc hcap hh ⟨_,hD⟩)
  have hrel := hr'.symm.trans hdj
  have hrn : r≠0 := by
    intro h
    rw [h,map_zero,zero_mul] at hrel
    exact (mul_ne_zero (mul_ne_zero two_poly hn) hd) hrel.symm
  have hm : M ∣ dc d M := by
    by_cases ha₀ : a=0
    · refine ⟨C ((2:K)⁻¹)*C r,?_⟩
      rw [ha₀,sub_zero] at hrel
      apply mul_left_cancel₀ (mul_ne_zero (two_poly (K:=K)) hn)
      calc
        _ = C r*M^2 := hrel.symm
        _ = _ := by
          have h : 2*C ((2:K)⁻¹) = 1 := by
            rw [←map_ofNat C 2,←map_mul,mul_inv_cancel₀ two_ne,map_one]
          linear_combination -C r*M^2*h
    apply factor_fixed ha₀ ha' ha
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hrn)).dvd_mul_right.mp
    exact ⟨C r*M-2*dc d M,by linear_combination -hrel⟩
  obtain ⟨s,hs⟩ := dc_scale hn hm
  have hsn : s≠0 := fun h => hd (by rw [hs,h,map_zero,zero_mul])
  refine ⟨M,r,s,hl,hr,hrn,hsn,hs,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (two_poly (K:=K)) hd)
    linear_combination C r*ht-dc d V*hrel
  · rw [hrel,hs];ring

end
section
variable {d : Derivation ℤ K K} {a b c V W U T M E A B P Q R J L : K[X]} {r s : K}
set_option maxHeartbeats 990000
set_option maxRecDepth 12000
theorem drop_n {c : K} {F : K[X]} (h : c≠0) :
    (C c*F).natDegree = F.natDegree := natDegree_C_mul h

theorem two_width (P : K[X]) : (2*P).natDegree=P.natDegree := by
  rw [←map_ofNat C 2,drop_n two_ne]

theorem four_width (P : K[X]) : (4*P).natDegree=P.natDegree := by
  rw [←map_ofNat C 4,drop_n four_ne]

theorem small_of_mul {P Q : K[X]} {n : ℕ} (h : P≠0) (h' : (P*Q).natDegree≤n) : Q.natDegree≤n := by
  by_cases hz : Q=0
  · simp [hz]
  rw [natDegree_mul h hz] at h'
  omega

theorem Secant.disc_width (h : Secant d a b V W U T M r s) (hm : M.natDegree≤1)
    (hv : V.natDegree≤2) (hw : W.natDegree≤2) (hu : U^2=a*V^2+b*V+c) :
    a.natDegree≤2 ∧ b.natDegree≤4 ∧ c.natDegree≤6 ∧ U.natDegree≤3 := by
  have ha : a.natDegree≤2 := by
    have he : C r*a = C r*M^2-2*(C s*M^2) := by linear_combination -h.conic
    rw [←drop_n (F:=a) h.nonzero,he]
    apply (natDegree_sub_le ..).trans
    rw [drop_n h.nonzero,two_width,drop_n h.moves,natDegree_pow]
    omega
  have hU : U.natDegree≤3 := by
    rw [←drop_n (F:=U) h.nonzero,h.ordinate,natDegree_neg]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add hm ((dc_width ..).trans hv))
  have hT : T.natDegree≤3 := by
    rw [show T=U-M*(V-W) by linear_combination -h.left]
    exact (natDegree_sub_le ..).trans (max_le hU ((natDegree_mul_le ..).trans
      (Nat.add_le_add hm ((natDegree_sub_le ..).trans (max_le hv hw)))))
  have hb : b.natDegree≤4 := by
    rw [show b=M*(U+T)-a*(V+W) by linear_combination -h.right]
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_mul_le ..).trans (Nat.add_le_add hm ((natDegree_add_le ..).trans (max_le hU hT))))
      ((natDegree_mul_le ..).trans (Nat.add_le_add ha ((natDegree_add_le ..).trans (max_le hv hw)))))
  refine ⟨ha,hb,?_,hU⟩
  rw [show c=U^2-(a*V^2+b*V) by linear_combination -hu]
  refine (natDegree_sub_le ..).trans (max_le ?_ ((natDegree_add_le ..).trans (max_le
    ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans (Nat.add_le_add hb hv)))))
  · rw [natDegree_pow];omega
  · rw [natDegree_pow];omega

theorem Secant.small (h : Secant d a b V W U T M r s)
    (hd : dc d A=0) (he : E.natDegree=0) (hen : E≠0)
    (ha : a=A^2-4*E*P) (hb : b=2*A*B-4*E*Q) (hc : c=B^2-4*E*R)
    (hU : U=2*E*J+A*V+B) (hT : T=2*E*L+A*W+B) (hu : U^2=a*V^2+b*V+c)
    (hj : J.natDegree≤3) (hl : L.natDegree≤3) (hv : V.natDegree≤2) (hw : W.natDegree≤2)
    (hf : (V-W).natDegree=2) :
    A.natDegree≤1 ∧ B.natDegree≤3 ∧ P.natDegree≤2 ∧ Q.natDegree≤4 ∧ R.natDegree≤6 := by
  have hl₀ : (M-A).natDegree≤1 := by
    by_cases hz : M-A=0
    · simp [hz]
    have hn : V-W≠0 := by intro hn;rw [hn,natDegree_zero] at hf;omega
    have hval : (M-A)*(V-W)=2*E*(J-L) := by linear_combination -h.left+hU-hT
    have hw₀ : ((M-A)*(V-W)).natDegree≤3 := by
      rw [hval]
      apply (natDegree_mul_le ..).trans
      rw [two_width,he,zero_add]
      exact (natDegree_sub_le ..).trans (max_le hj hl)
    rw [natDegree_mul hz hn,hf] at hw₀
    omega
  have hm : M.natDegree≤1 := by
    have h' := (dc_width d (M-A)).trans hl₀
    rwa [map_sub,hd,sub_zero,h.scales,drop_n h.moves] at h'
  have hA : A.natDegree≤1 := by
    rw [show A=M-(M-A) by ring]
    exact (natDegree_sub_le ..).trans (max_le hm hl₀)
  obtain ⟨ha',hb',hc',hU'⟩ := h.disc_width hm hv hw hu
  have hB : B.natDegree≤3 := by
    rw [show B=U-(2*E*J+A*V) by linear_combination -hU]
    apply (natDegree_sub_le ..).trans
    refine max_le hU' ((natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_)
      ((natDegree_mul_le ..).trans (Nat.add_le_add hA hv))))
    rw [two_width,he,zero_add];exact hj
  have h₄ : 4*E≠0 := mul_ne_zero four_poly hen
  refine ⟨hA,hB,small_of_mul h₄ ?_,small_of_mul h₄ ?_,small_of_mul h₄ ?_⟩
  · rw [show 4*E*P=A^2-a by linear_combination ha]
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow];omega
  · rw [show 4*E*Q=2*A*B-b by linear_combination hb]
    apply (natDegree_sub_le ..).trans
    apply max_le _ hb'
    apply (natDegree_mul_le ..).trans
    rw [two_width];omega
  · rw [show 4*E*R=B^2-c by linear_combination hc]
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow];omega

end
end
end
section
open FormalFlow MvPolynomial
section
open scoped Pointwise
variable {k : Type} [Field k] {a b : ℕ}
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
variable {H F G : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
private theorem bounded (h₁ : degreeOf 1 H≤a) (h₂ : degreeOf 2 H=0) (h₃ : degreeOf 3 H=0) :
    weightedTotalDegree Fin.val H≤a := by
  apply Finset.sup_le
  intro m hm
  have ht := (le_degreeOf_of_mem_support 1 hm).trans h₁
  have hu := le_degreeOf_of_mem_support 2 hm
  have hv := le_degreeOf_of_mem_support 3 hm
  rw [Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul]
  omega

private theorem weighted_add (hf : weightedTotalDegree Fin.val F≤a)
    (hg : weightedTotalDegree Fin.val G≤a) : weightedTotalDegree Fin.val (F+G)≤a := by
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with e|e
  · exact (le_weightedTotalDegree _ e).trans hf
  exact (le_weightedTotalDegree _ e).trans hg

private theorem weighted_mul (hf : weightedTotalDegree Fin.val F≤a)
    (hg : weightedTotalDegree Fin.val G≤b) : weightedTotalDegree Fin.val (F*G)≤a+b := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul F G hm)
  rw [map_add]
  exact Nat.add_le_add ((le_weightedTotalDegree _ hx).trans hf) ((le_weightedTotalDegree _ hy).trans hg)

private theorem weighted_X (i : Fin 4) : weightedTotalDegree Fin.val («X» i : Law) ≤ (i.val : ℕ) := by
  apply Finset.sup_le
  intro m hm
  simp only [support_X,Finset.mem_singleton] at hm
  rw [hm,Finsupp.weight_single,one_smul]

private theorem written_degree (F : Polynomial (Form k)) (i : Fin 4) (hi : i≠0) :
    degreeOf i (write F) ≤ F.natDegree * degreeOf i («X» 1 : Law) := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  rw [map_mul,write_C,map_pow,show write (Polynomial.X : Polynomial (Form k))=«X» 1 by simp [write]]
  apply (degreeOf_mul_le ..).trans
  rw [level_zero _ hi,zero_add]
  exact (degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem written_zero (F : Polynomial (Form k)) : degreeOf 3 (write F)=0 := by
  simpa [degreeOf_X] using written_degree F 3 Dp

theorem weight_emit (F : Form k) :
    weightedTotalDegree Fin.val (emit 0 F)≤(pack 3 F).natDegree := by
  rw [←write_pack]
  refine bounded ?_ ?_ (written_zero _)
  · simpa [degreeOf_X] using written_degree (pack 3 F) 1 Dp
  · simpa [degreeOf_X] using written_degree (pack 3 F) 2 Dp

theorem weight_small (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hE : (pack 3 (part H 0 2)).natDegree=0)
    (hA : (pack 3 (part H 1 1)).natDegree≤1) (hB : (pack 3 (part H 0 1)).natDegree≤3)
    (hP : (pack 3 (part H 2 0)).natDegree≤2) (hQ : (pack 3 (part H 1 0)).natDegree≤4)
    (hR : (pack 3 (part H 0 0)).natDegree≤6) : weightedTotalDegree Fin.val H≤6 := by
  have h₂ : weightedTotalDegree Fin.val («X» 2 : Law)≤2 := weighted_X 2
  have h₃ : weightedTotalDegree Fin.val («X» 3 : Law)≤3 := weighted_X 3
  rw [assembled hw he hc 0,pow_two,pow_two]
  exact weighted_add (weighted_add (weighted_mul ((weight_emit _).trans hE.le) (weighted_mul h₃ h₃))
    (weighted_mul (weighted_add (weighted_mul ((weight_emit _).trans hA) h₂)
      ((weight_emit _).trans hB)) h₃)) (weighted_add (weighted_add
      (weighted_mul ((weight_emit _).trans hP) (weighted_mul h₂ h₂))
      (weighted_mul ((weight_emit _).trans hQ) h₂)) ((weight_emit _).trans hR))

end
section
variable {k K : Type} [Field k] [Field K]
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
def column (i : Fin 4) (m : Form k →+* K) : Form k →+* Polynomial K :=
  (Polynomial.mapRingHom m).comp (pack i)

theorem column_width {m : Form k →+* K} (hi : Function.Injective m) (i : Fin 4) (F : Form k) :
    (column i m F).natDegree=(pack i F).natDegree :=
  Polynomial.natDegree_map_eq_of_injective hi _

theorem column_injective {m : Form k →+* K} (hi : Function.Injective m) :
    Function.Injective (column 3 m) :=
  (Polynomial.map_injective m hi).comp pack_injective

theorem column_free {F : Form k} (i : Fin 4) (m : Form k →+* K) (hF : degreeOf 3 F=0) :
    column i m F=column 3 m F := by
  change (pack i F).map m=(pack 3 F).map m
  apply congrArg (Polynomial.map m)
  refine MvPolynomial.hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext a;simp [pack]
  fin_cases j
  · simp [pack]
  · simp [pack]
  · simp [pack]
  exact (mem_vars_iff_degreeOf_ne_zero.mp hj hF).elim

theorem degree_obstruction {U : Law} (hh : degreeOf 3 H=2) (hu : U≠0)
    (hd : degreeOf 3 U≤1) (h : H∣U) : False := by
  obtain ⟨V,hV⟩ := h
  have hn : H*V≠0 := hV ▸ hu
  rw [hV,degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hh] at hd
  omega

theorem write_unit (h : Prime H) (hh : degreeOf 3 H=2) {T : Polynomial (Form k)}
    (hd : write T ∣ H) : IsUnit (write T) := by
  obtain ⟨V,hV⟩ := hd
  rcases h.irreducible.isUnit_or_isUnit hV with hu|hu
  · exact hu
  have ht : H∣write T := by
    apply hu.dvd_mul_right.mp
    rw [←hV]
  exact (degree_obstruction hh (left_ne_zero_of_mul (hV ▸ h.ne_zero))
     (by rw [written_zero];decide) ht).elim

variable [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "ν" => (algebraMap (Form k) K)
local notation "p" => column 3 ν

theorem primitive (hw : weightedTotalDegree Fin.val H≤7) (hh : degreeOf 3 H=2)
    (h : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hE : (p (part H 0 2)).natDegree=1)
    (hA : p (part H 0 2)∣p (part H 1 1)) (hB : p (part H 0 2)∣p (part H 0 1))
    (hP : p (part H 0 2)∣p (part H 2 0)) (hQ : p (part H 0 2)∣p (part H 1 0))
    (hR : p (part H 0 2)∣p (part H 0 0)) : False := by
  letI : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  let E := pack 3 (part H 0 2)
  let T := E.primPart
  have hh' (A : Form k) (hd : p (part H 0 2)∣p A) : write T ∣ emit 0 A := by
    rw [←write_pack]
    apply map_dvd
    exact E.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K:=K)
      (dvd_trans ((Polynomial.mapRingHom ν).map_dvd E.primPart_dvd) hd)
  have hdep : write T∣H := by
    rw [assembled hw he hc 0]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hh' _ dvd_rfl) _)
      (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (hh' _ hA) _) (hh' _ hB)) _))
      (dvd_add (dvd_add (dvd_mul_of_dvd_left (hh' _ hP) _) (dvd_mul_of_dvd_left (hh' _ hQ) _))
        (hh' _ hR))
  obtain ⟨c,_,hc'⟩ := isUnit_iff_eq_C_of_isReduced.mp (write_unit h hh hdep)
  have hdeg : degreeOf 1 (write E)=0 := by
    rw [E.eq_C_content_mul_primPart,map_mul,write_C,show write E.primPart=C c from hc']
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_mul_le ..).trans
    rw [level_zero _ Dp,degreeOf_C,zero_add]
  have hw' := read_zero hdeg
  rw [show E=pack 3 (part H 0 2) from rfl,write_pack,read_emit,fixed_free _ (part_free ..)] at hw'
  rw [column_width (IsFractionRing.injective ..),hw'] at hE
  contradiction

end
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf pderiv eval₂Hom)
variable {k K : Type} [Field k] [Field K]
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
variable {P Q : Form k} {m : Form k →+* K}
set_option maxHeartbeats 1450000
set_option maxRecDepth 13000
theorem left_injective (hi : Function.Injective m) : Function.Injective (column 2 m) := by
  let p := Equiv.swap (2:Fin 4) 3
  have hh : (evalRingHom (Y₀ 3)).comp (pack 2) = (MvPolynomial.rename p).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [pack]
    intro i;fin_cases i <;> simp [pack,p,Equiv.swap_apply_def]
  have hp : Function.Injective (pack 2 : Form k →+* _) := by
    intro a b h
    apply MvPolynomial.rename_injective _ p.injective
    change (MvPolynomial.rename p).toRingHom a=(MvPolynomial.rename p).toRingHom b
    rw [←hh,RingHom.comp_apply,RingHom.comp_apply,h]
  exact (Polynomial.map_injective m hi).comp hp

theorem column_bound (m : Form k →+* K) (i : Fin 4) (F : Form k) :
    (column i m F).natDegree≤degreeOf 2 F := by
  have he : column i m=curve (m.comp c₀) (m (Y₀ 0)) (m (Y₀ 1)) 0 (m (Y₀ i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [column,pack,curve]
    intro j;fin_cases j <;> simp [column,pack,curve]
  rw [he];exact curve_width ..

private theorem width_side (F : Form k) : degreeOf 2 (Rank.side F)≤degreeOf 2 F+1 := by
  apply (MvPolynomial.degreeOf_add_le ..).trans
  refine max_le ((PoleChart.partial_degree _ _ _).trans (Nat.le_succ _))
    ((MvPolynomial.degreeOf_mul_le ..).trans ?_)
  rw [MvPolynomial.degreeOf_X_self,add_comm 1]
  exact Nat.add_le_add_right (PoleChart.partial_degree ..) _

theorem width_pulse [CharP k 2130706433] (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) :
    degreeOf 2 (pulse P Q)≤3 := by
  have hd : degreeOf 2 (pderiv 2 P)≤1 := by
    by_cases he : degreeOf 2 P=0
    · exact (PoleChart.partial_degree ..).trans (by omega)
    have := partial_lt (Nat.pos_of_ne_zero he)
    omega
  refine (MvPolynomial.degreeOf_sub_le ..).trans (max_le
    ((MvPolynomial.degreeOf_add_le ..).trans (max_le
      ((MvPolynomial.degreeOf_mul_le ..).trans ?_) ((MvPolynomial.degreeOf_mul_le ..).trans ?_)))
    ((MvPolynomial.degreeOf_mul_le ..).trans ?_))
  · have := width_side P;omega
  · omega
  · have := width_side Q;omega

theorem diff_extend [Algebra (Form k) K] [IsFractionRing (Form k) K] :
    let μ := algebraMap (Form k) K
    ∃ d : Derivation ℤ K K, ∀ F : Form k, d (μ F)=μ (pderiv 2 F) := by
  intro μ
  let D := (pderiv (R:=k) (σ:=Fin 4) 2).restrictScalars ℤ
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hf : Fractions μ := by
    intro x
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=Form k) x
    have hn : μ b≠0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hb)
    exact ⟨a,b,hn,(div_eq_iff hn).mp he⟩
  exact hf.extend (D:=D) (by
    intro F hF
    rw [RingHom.mem_ker,map_eq_zero_iff _ hi] at hF
    rw [RingHom.mem_ker,hF,map_zero,map_zero])

variable {d : Derivation ℤ K K}

theorem dc_left (hd : ∀ F : Form k, d (m F)=m (pderiv 2 F)) (F : Form k) :
    dc d (column 2 m F) = column 2 m (pderiv 3 F) := by
  have hc : dc d (Polynomial.X : K[X])=0 := by
    ext n;rw [dc_coeff,coeff_X,coeff_zero];split <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack,dc_C,hd,MvPolynomial.pderiv_C]
  | add A B ha hb => simp only [map_add,ha,hb]
  | mul_X A i ha =>
    have hx : dc d (column 2 m (Y₀ i))=column 2 m (pderiv 3 (Y₀ i)) := by
      fin_cases i <;> simp [column,pack,dc_C,hd,hc,MvPolynomial.pderiv_X,Pi.single_apply]
    rw [MvPolynomial.pderiv_mul,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ha,hx,
      map_add,map_mul,map_mul]
    ring

theorem dc_right (hd : ∀ F : Form k, d (m F)=m (pderiv 2 F)) (F : Form k) :
    dc d (column 3 m F)=0 := by
  have hc : dc d (Polynomial.X : K[X])=0 := by
    ext n;rw [dc_coeff,coeff_X,coeff_zero];split <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack,dc_C,hd,MvPolynomial.pderiv_C]
  | add A B ha hb => simp only [map_add,ha,hb,add_zero]
  | mul_X A i ha =>
    have hx : dc d (column 3 m (Y₀ i))=0 := by
      fin_cases i <;> simp [column,pack,dc_C,hd,hc,MvPolynomial.pderiv_X,Pi.single_apply]
    rw [map_mul,Derivation.leibniz,ha,hx,smul_zero,smul_zero,add_zero]

theorem diff_live [CharP k 2130706433] [Infinite k] {V : K[X]}
    (hi : Function.Injective m) (hd : ∀ F : Form k, d (m F)=m (pderiv 2 F))
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (he : column 2 m P=column 2 m Q*V) : dc d V≠0 := by
  intro hz
  have hv := congrArg (dc d) he
  rw [Derivation.leibniz,hz,smul_zero,zero_add,smul_eq_mul] at hv
  apply wronskian hpq h₁ h₂
  apply left_injective hi
  rw [map_sub,map_mul,map_mul,←dc_left hd,←dc_left hd,hv,he,map_zero]
  ring

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Singular Singular.Fine
variable {k : Type} [Field k]
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
def discLead (H : Law) : Form k := -4*part H 0 2*part H 3 0
def discQuad (H : Law) : Form k := (part H 1 1)^2-4*part H 0 2*part H 2 0
def discLin (H : Law) : Form k := 2*part H 1 1*part H 0 1-4*part H 0 2*part H 1 0
def discConst (H : Law) : Form k := (part H 0 1)^2-4*part H 0 2*part H 0 0

private theorem unscale_homogeneous {A : Type} [CommRing A] [IsDomain A]
    {E a b c P Q J : A} (hQ : Q≠0)
    (h : E*(Q*J)^2 +(a*P*Q+b*Q^2)*Q*(Q*J)+c*Q^3=0) :
    E*J^2 + (a*P*Q+b*Q^2)*J + c*Q=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hQ)
  rw [mul_zero]
  linear_combination h

private theorem complete_homogeneous {A : Type} [CommRing A] {E a b c₃ c₂ c₁ c₀ P Q J : A}
    (h : E*J^2+(a*P*Q+b*Q^2)*J+(c₃*P^3+c₂*P^2*Q+c₁*P*Q^2+c₀*Q^3)*Q=0) :
    (2*E*J+a*P*Q+b*Q^2)^2 =
      (-4*E*c₃)*(P^3*Q)+(a^2-4*E*c₂)*(P^2*Q^2)+
      (2*a*b-4*E*c₁)*(P*Q^3)+(b^2-4*E*c₀)*Q^4 := by
  linear_combination (4*E*h)

theorem cleared_cubic_disc (h : Aster71.Plane.QuadTaylor.FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hq : degreeOf 2 Q=0) (hQ : Q≠0) :
    (echo H P Q)^2 = discLead H*(P^3*Q)+discQuad H*(P^2*Q^2)+
      discLin H*(P*Q^3)+discConst H*Q^4 := by
  have ht := cleared_eq_zero h hw
  simp only [cleared,pulse_eq P hq,he,zero_mul,zero_add] at ht
  have h₀ : part H 0 2*(pulse P Q)^2+
      (part H 1 1*P*Q+part H 0 1*Q^2)*(pulse P Q)+
      (part H 3 0*P^3+part H 2 0*P^2*Q+part H 1 0*P*Q^2+part H 0 0*Q^3)*Q=0 := by
    exact unscale_homogeneous hQ ht
  simpa only [echo,he,zero_mul,add_zero,discLead,discQuad,discLin,discConst] using
    complete_homogeneous h₀

theorem cubic_disc_value {L : Type} [Field L]
    (h : Aster71.Plane.QuadTaylor.FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (ω : Form k →+* L) (hω : ω Q≠0) :
    (ω (echo H P Q)/(ω Q)^2)^2 =
      (cubicDisc (ω (discLead H)) (ω (discQuad H)) (ω (discLin H))
        (ω (discConst H))).eval (ω P/ω Q) := by
  have hh := congrArg ω (cleared_cubic_disc h hw he hq hQ)
  simp only [map_pow,map_add,map_mul] at hh
  simp only [cubicDisc,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow]
  field_simp [hω]
  linear_combination hh

end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial FormalFlow
set_option maxHeartbeats 1850000
set_option maxRecDepth 14000
private theorem chord_product {D : Type} [CommRing D] {E A B C₂ C₁ C₀ x y p q u a b c H : D}
    (hh : H=E*y^2+(A*x+B)*y+(C₂*x^2+C₁*x+C₀))
    (ha : a=A^2-4*E*C₂) (hb : b=2*A*B-4*E*C₁) (hc : c=B^2-4*E*C₀)
    (hd : b^2-4*a*c=0)
    (hu : u^2=a*(p^2*q^2)+b*(p*q^3)+c*q^4) :
    (2*u*(2*E*y+A*x+B)-((2*a*p*q+b*q^2)*x+(b*p*q+2*c*q^2)))*
    (2*u*(2*E*y+A*x+B)+((2*a*p*q+b*q^2)*x+(b*p*q+2*c*q^2)))=H*(16*E*u^2) := by
  have hval : (2*E*y+A*x+B)^2=4*E*H+a*x^2+b*x+c := by
    linear_combination -4*E*hh-x^2*ha-x*hb-hc
  linear_combination 4*u^2*hval+4*(a*x^2+b*x+c)*hu-(p*q-x*q^2)^2*hd

variable {k : Type} [Field k]
local notation "Law" => MvPolynomial (Fin 4) (Polynomial k)
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}

private theorem choose_emit [Infinite k] {F : Form k} (h : F≠0) : ∃ z : k, emit z F≠0 := by
  by_contra! hn
  apply h
  apply MvPolynomial.funext
  intro x
  have he : Label.fixed (x 3) F=0 := by
    apply pack_injective
    rw [←read_emit,hn,map_zero,map_zero]
  have ht := Label.fixed_at x (x 3) F
  rw [he,map_zero,show ![x 0,x 1,x 2,x 3]=x by funext i;fin_cases i <;> rfl] at ht
  exact ht.symm.trans (map_zero _).symm

private theorem affine_width (z : k) (U A B : Form k) (i : Fin 4) : 
    degreeOf 3 (emit z U*(emit z A*«X» i+emit z B)) ≤ 1 := by
  apply (degreeOf_mul_le ..).trans
  rw [emit_degree,zero_add]
  refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw [emit_degree,zero_add,degreeOf_X];split <;> decide
  · rw [emit_degree];decide

private theorem degree_ordinate (z : k) (U E A B : Form k) :
    degreeOf 3 (2*emit z U*(2*emit z E*«X» 3+emit z A*«X» 2+emit z B)) ≤ 1 := by
  have h₀ : degreeOf 3 (2 : Law)=0 := by
    rw [←map_ofNat (C : Polynomial k →+* Law) 2,degreeOf_C]
  apply (degreeOf_mul_le ..).trans
  apply (Nat.add_le_add_right (degreeOf_mul_le ..) _).trans
  rw [h₀,emit_degree,zero_add,zero_add]
  refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))) ?_)
  · apply (Nat.add_le_add_right (degreeOf_mul_le ..) _).trans
    rw [h₀,emit_degree,degreeOf_X_self]
  · rw [emit_degree,degreeOf_X];decide
  · rw [emit_degree];decide

theorem disc_ne [CharP k 2130706433] [Infinite k]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hy : echo H P Q≠0) :
    (discLin H)^2-4*discQuad H*discConst H≠0 := by
  obtain ⟨z,hz⟩ := choose_emit hy
  have hE : emit z (part H 0 2)≠0 :=
    emit_ne (by rw [fixed_free _ (part_free ..)];exact part_ne hw hh)
  have h16 : (16:Law)≠0 := by
    have hn : (16:k)≠0 := by simpa using (mt (CharP.cast_eq_zero_iff k 2130706433 16).mp Dp)
    rw [←map_ofNat (C : Polynomial k →+* Law) 16,←map_ofNat (Polynomial.C : k →+* Polynomial k) 16]
    exact (map_ne_zero_iff _ (C_injective _ _)).mpr ((map_ne_zero_iff _ Polynomial.C_injective).mpr hn)
  intro hd
  have hs := cleared_cubic_disc h hw he hq hQ
  rw [discLead,hc,mul_zero,zero_mul,zero_add] at hs
  have h₀ := congrArg (emit z) hd
  have h₁ := congrArg (emit z) hs
  simp only [map_zero,map_sub,map_ofNat,map_mul,map_add,map_pow] at h₀ h₁
  have ht := chord_product (assembled hw he hc z)
    (a:=emit z (discQuad H)) (by simp only [discQuad,map_ofNat,map_pow,map_mul,map_sub])
    (b:=emit z (discLin H)) (by simp only [discLin,map_ofNat,map_pow,map_mul,map_sub])
    (c:=emit z (discConst H)) (by simp only [discConst,map_ofNat,map_pow,map_mul,map_sub]) h₀ h₁
  have hn := mul_ne_zero hprime.ne_zero (mul_ne_zero (mul_ne_zero h16 hE) (pow_ne_zero 2 hz))
  rw [←ht] at hn
  have hi := degree_ordinate z (echo H P Q) (part H 0 2) (part H 1 1) (part H 0 1)
  have hj := affine_width z 1 (2*discQuad H*P*Q+discLin H*Q^2)
    (discLin H*P*Q+2*discConst H*Q^2) 2
  simp only [map_one,map_ofNat,map_mul,map_add,map_pow,one_mul] at hj
  rcases hprime.dvd_mul.mp (Dvd.intro _ ht.symm) with hd|hd
  · exact degree_obstruction hh (left_ne_zero_of_mul hn)
      ((degreeOf_sub_le ..).trans (max_le hi hj)) hd
  · exact degree_obstruction hh (right_ne_zero_of_mul hn)
      ((degreeOf_add_le ..).trans (max_le hi hj)) hd

end
section
set_option linter.all false
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
variable {d : Derivation ℤ K K} {a b V W U T M E A B P Q R J L : K[X]} {r s : K}
set_option maxHeartbeats 1150000
set_option maxRecDepth 13000
private theorem dc_dvd {S : K[X]} (he : dc d E=0) (h : E∣S) : E∣dc d S := by
  obtain ⟨V,rfl⟩ := h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,he,mul_zero,add_zero]
  exact dvd_mul_right .. 

private theorem tail_dvd (hA : E∣A) (hB : E∣B) (hP : E∣P)
    (hv : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0) : E ∣ Q*V+R := by
  rw [show Q*V+R = -(E*J^2+(A*V+B)*J+P*V^2) by linear_combination hv]
  exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_right ..)
    (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hA V) hB) J))
    (dvd_mul_of_dvd_left hP _))

theorem Secant.common (h : Secant d a b V W U T M r s)
    (hd : dc d A=0) (he : E.natDegree=1) (hed : dc d E=0) (hw : dc d W=0)
    (ha : a=A^2-4*E*P)
    (hU : U=2*E*J+A*V+B) (hT : T=2*E*L+A*W+B)
    (hv₁ : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0)
    (hw₁ : E*L^2+(A*W+B)*L+(P*W^2+Q*W+R)=0)
    (hp : IsCoprime (V-W) (U+T)) : E∣A ∧ E∣B ∧ E∣P ∧ E∣Q ∧ E∣R := by
  have hn : E≠0 := fun hz => by rw [hz,natDegree_zero] at he;omega
  have hi : Irreducible E := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree hn,he];rfl)
  have hr : IsUnit (C r) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h.nonzero)
  have hs : IsUnit (C s) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h.moves)
  have hF : ¬ E∣V-W := by
    intro hh
    have hh' := dc_dvd hed hh
    rw [map_sub,hw,sub_zero] at hh'
    have hu : E∣U := by
      apply hr.dvd_mul_left.mp
      rw [h.ordinate]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hh' M)
    have ht : E∣T := by
      rw [show T=U-M*(V-W) by linear_combination -h.left]
      exact dvd_sub hu (dvd_mul_of_dvd_right hh M)
    exact hi.not_isUnit (hp.isUnit_of_dvd' hh (dvd_add hu ht))
  have hma : E∣M-A := by
    have hx : (M-A)*(V-W) = E*(2*(J-L)) := by linear_combination -h.left+hU-hT
    exact (hi.prime.dvd_mul.mp ⟨_,hx⟩).resolve_right hF
  have hm : E∣M := by
    have hh := dc_dvd hed hma
    rw [map_sub,hd,sub_zero,h.scales] at hh
    exact hs.dvd_mul_left.mp hh
  have hA : E∣A := by simpa only [sub_sub_cancel] using dvd_sub hm hma
  have hB : E∣B := by
    have hu : E∣U := by
      apply hr.dvd_mul_left.mp
      rw [h.ordinate]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hm _)
    rw [show B=U-(2*E*J+A*V) by linear_combination -hU]
    exact dvd_sub hu (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) J) (dvd_mul_of_dvd_left hA V))
  have ha' : E^2∣a := by
    apply hr.dvd_mul_left.mp
    rw [show C r*a=(C r-2*C s)*M^2 by linear_combination -h.conic]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 2) _
  have hP : E∣P := by
    have h₄ : IsUnit (4:K[X]) := by
      rw [←map_ofNat C 4];exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr four_ne)
    apply (mul_dvd_mul_iff_left hn).mp
    apply h₄.dvd_mul_left.mp
    rw [←mul_assoc,←pow_two,show 4*E*P=A^2-a by linear_combination ha]
    exact dvd_sub (pow_dvd_pow_of_dvd hA 2) ha'
  have h₁ := tail_dvd hA hB hP hv₁
  have h₂ := tail_dvd hA hB hP hw₁
  have hQ : E∣Q := by
    have hh : E∣Q*(V-W) := by
      rw [show Q*(V-W)=(Q*V+R)-(Q*W+R) by ring]
      exact dvd_sub h₁ h₂
    exact (hi.prime.dvd_mul.mp hh).resolve_right hF
  exact ⟨hA,hB,hP,hQ,(dvd_add_right (dvd_mul_of_dvd_left hQ V)).mp h₁⟩

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)} {m : Form k →+* K}
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
def term (m : Form k →+* K) (H : MvPolynomial (Fin 4) k[X]) (i j : ℕ) :=
  column 3 m (part H i j)

structure Side (m : Form k →+* K) (i : Fin 4) (P Q : Form k)
    (H : MvPolynomial (Fin 4) k[X]) (V J U : K[X]) : Prop where
  slope : column i m P=column i m Q*V
  value : column i m (echo H P Q)=column i m Q^2*U
  width : V.natDegree≤2
  widthJ : J.natDegree≤3
  equation : term m H 0 2*J^2+(term m H 1 1*V+term m H 0 1)*J+
    (term m H 2 0*V^2+term m H 1 0*V+term m H 0 0)=0
  trace : U=2*term m H 0 2*J+term m H 1 1*V+term m H 0 1

theorem solve [CharP k 2130706433] [CharP K 2130706433] (m : Form k →+* K) (i : Fin 4) (h : FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H≤7) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hn : column i m Q≠0) :
    ∃ V J U : K[X], Side m i P Q H V J U := by
  let f := column i m
  have hunit : IsUnit (f Q) := by
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hq))]
    have hne := hn
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hq))] at hne
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hne))
  obtain ⟨V,hV⟩ : f Q∣f P := hunit.dvd
  obtain ⟨J,hJ⟩ : f Q^2∣f (pulse P Q) := (hunit.pow 2).dvd
  let U := 2*term m H 0 2*J+term m H 1 1*V+term m H 0 1
  have hd (i' j' : ℕ) : f (part H i' j')=term m H i' j' :=
    column_free i m (part_free ..)
  refine ⟨V,J,U,hV,?_,?_,?_,?_,rfl⟩
  · change f (echo H P Q)=f Q^2*U
    simp only [echo,he,map_add,map_mul,map_zero,map_pow,map_ofNat,hd,hJ,hV,U]
    ring
  · apply small_of_mul hn
    rw [←hV]
    exact (column_bound m i P).trans hp
  · apply small_of_mul (pow_ne_zero 2 hn)
    rw [←hJ]
    exact (column_bound m i _).trans (width_pulse hp hq)
  · have h₀ : f (Ray.chartJetFull P Q)=f Q^3*J := by
      rw [pulse_eq P hq,map_mul,hJ];ring
    have h₁ := h.specialize hw f V J hn hV h₀
    rw [expand hw,he,hc,map_zero,zero_mul,zero_mul,zero_add,zero_add] at h₁
    simpa only [hd] using h₁

variable {V J U : K[X]} {i : Fin 4}

theorem Side.conic (h : Side m i P Q H V J U) :
    U^2=column 3 m (discQuad H)*V^2+column 3 m (discLin H)*V+column 3 m (discConst H) := by
  rw [h.trace]
  simp only [discQuad,discLin,discConst,map_sub,map_pow,map_mul,map_ofNat]
  have hh := h.equation
  unfold term at hh ⊢
  linear_combination 4*column 3 m (part H 0 2)*hh

theorem Side.right_const (h : Side m 3 P Q H V J U)
    {d : Derivation ℤ K K} (hd : ∀ F : Form k, d (m F)=m (pderiv 2 F))
    (hn : column 3 m Q≠0) : dc d V=0 ∧ dc d U=0 := by
  have hv := congrArg (dc d) h.slope
  have hu := congrArg (dc d) h.value
  rw [dc_right hd,Derivation.leibniz,dc_right hd,smul_eq_mul,smul_zero,add_zero] at hv
  rw [dc_right hd,←map_pow,Derivation.leibniz,dc_right hd,smul_eq_mul,smul_zero,add_zero,map_pow] at hu
  exact ⟨(mul_eq_zero.mp hv.symm).resolve_left hn,
    (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ hn)⟩

theorem term_cap (m : Form k →+* K) (hw : weightedTotalDegree Fin.val H≤7) {i j n : ℕ}
    (ht : 7≤n+2*i+3*j) : (term m H i j).natDegree≤n := by
  apply (column_bound ..).trans
  by_cases h : part H i j=0
  · simp [h]
  · have := part_degree hw h;omega

theorem disc_cap [CharP K 2130706433] (m : Form k →+* K) (hw : weightedTotalDegree Fin.val H≤7) :
    (column 3 m (discQuad H)).natDegree<2130706433 ∧
    (column 3 m (discLin H)^2-4*column 3 m (discQuad H)*column 3 m (discConst H)).natDegree<2130706433 := by
  have hE := term_cap m hw (by decide : 7≤1+2*0+3*2)
  have hA := term_cap m hw (by decide : 7≤2+2*1+3*1)
  have hB := term_cap m hw (by decide : 7≤4+2*0+3*1)
  have hP := term_cap m hw (by decide : 7≤3+2*2+3*0)
  have hQ := term_cap m hw (by decide : 7≤5+2*1+3*0)
  have hR := term_cap m hw (by decide : 7≤7+2*0+3*0)
  unfold term at hE hA hB hP hQ hR
  have ha : (column 3 m (discQuad H)).natDegree≤4 := by
    rw [discQuad,map_sub,map_mul,map_mul,map_pow,map_ofNat]
    apply (natDegree_sub_le ..).trans
    refine max_le ?_ ((natDegree_mul_le ..).trans ?_)
    · rw [natDegree_pow];omega
    · rw [four_width];omega
  have hb : (column 3 m (discLin H)).natDegree≤6 := by
    rw [discLin,map_sub,map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat]
    apply (natDegree_sub_le ..).trans
    refine max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_)
    · rw [two_width];omega
    · rw [four_width];omega
  have hc : (column 3 m (discConst H)).natDegree≤8 := by
    rw [discConst,map_sub,map_mul,map_mul,map_pow,map_ofNat]
    apply (natDegree_sub_le ..).trans
    refine max_le ?_ ((natDegree_mul_le ..).trans ?_)
    · rw [natDegree_pow];omega
    · rw [four_width];omega
  refine ⟨by omega,lt_of_le_of_lt (natDegree_sub_le ..) ?_⟩
  rw [natDegree_pow]
  exact max_lt (by omega) (lt_of_le_of_lt (natDegree_mul_le ..) (by rw [four_width];omega))

end
section
set_option linter.all false
open Polynomial
variable {K L : Type} [Field K] [Field L]
set_option maxHeartbeats 960000
theorem no_cut {F G : L[X]} {x : L} (hn : F≠0) (hu : F.natDegree≤2)
    (hf : F.eval x=0) (hg : G.eval x≠0) (hbad : ¬ F ∣ («X»-C x)*G) :
    F.natDegree=2 ∧ IsCoprime F G := by
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr hf
  have hun : U≠0 := right_ne_zero_of_mul (hU ▸ hn)
  have hd : ¬U∣G := fun h => hbad (by rw [hU];exact mul_dvd_mul_left _ h)
  have hpos : U.natDegree≠0 := by
    intro h
    apply hd
    have hh : IsUnit U := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hun,h];rfl)
    exact hh.dvd
  have hw : F.natDegree=1+U.natDegree := by
    rw [hU,natDegree_mul (X_sub_C_ne_zero _) hun,natDegree_X_sub_C]
  have hi : Irreducible U := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree hun,show U.natDegree=1 by omega];rfl)
  have hp : IsCoprime («X»-C x) G := (irreducible_of_degree_eq_one (degree_X_sub_C x)).coprime_iff_not_dvd.mpr
    (fun h => hg (dvd_iff_isRoot.mp h))
  refine ⟨by omega,?_⟩
  rw [hU];exact hp.mul_left (hi.coprime_iff_not_dvd.mpr hd)

theorem force_cut {F G : K[X]} (ψ : K →+* L) {D : L[X]} {x : L}
    (hcap : F.natDegree≤2) (h : F.natDegree=2 → IsCoprime F G → False)
    (hn : D*F.map ψ ≠0) (hf : (D*F.map ψ).eval x=0) (hg : (D^2*G.map ψ).eval x≠0) :
    D*F.map ψ ∣ («X»-C x)*(D^2*G.map ψ) := by
  rw [eval_mul,eval_pow] at hg
  rw [eval_mul] at hf
  have hdn : D.eval x≠0 := fun hz => (left_ne_zero_of_mul hg) (by rw [hz];simp)
  have h₀ : F.map ψ ∣ («X»-C x)*G.map ψ := by
    by_contra hb
    obtain ⟨hl,hc⟩ := no_cut (right_ne_zero_of_mul hn) (natDegree_map_le.trans hcap)
      ((mul_eq_zero.mp hf).resolve_left hdn) (right_ne_zero_of_mul hg) hb
    rw [natDegree_map_eq_of_injective ψ.injective] at hl
    apply h hl
    apply IsRelPrime.isCoprime
    intro P hp hq
    exact (Polynomial.isUnit_map ψ).mp (hc.isUnit_of_dvd' ((mapRingHom ψ).map_dvd hp)
      ((mapRingHom ψ).map_dvd hq))
  obtain ⟨T,hT⟩ := h₀
  exact ⟨D*T,by linear_combination D^2*hT⟩

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial FormalFlow
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K L : Type} [Field k] [Field K] [Field L]
variable {P Q R S : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 1650000
set_option maxRecDepth 15000
theorem high [CharP K 2130706433] {V W J L₁ U T : K[X]}
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hw : weightedTotalDegree Fin.val H≤7) (hh : degreeOf 3 H=2)
    (hprime : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hS : S≠0) (hs : degreeOf 2 S=0)
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (p : Side μ 2 P Q H V J U) (q : Side μ 3 R S H W L₁ T)
    (hf : (V-W).natDegree=2) (hcop : IsCoprime (V-W) (U+T)) :
    weightedTotalDegree Fin.val H≤6 := by
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hi₃ := column_injective hi
  have hi₂ := left_injective hi
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ hi₂).mpr hQ
  have hs' : π₃ S≠0 := (map_ne_zero_iff _ hi₃).mpr hS
  have hd : (discLin H)^2-4*discQuad H*discConst H≠0 := by
    by_cases hz : echo H P Q≠0
    · exact disc_ne h hw hh hprime he hc hQ hq hz
    by_cases hy : echo H R S≠0
    · exact disc_ne h' hw hh hprime he hc hS hs hy
    have hu := p.value
    have ht := q.value
    rw [not_ne_iff.mp hz,map_zero] at hu
    rw [not_ne_iff.mp hy,map_zero] at ht
    have h₀ : U+T=0 := by
      rw [(mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero 2 hq'),
        (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero 2 hs'),zero_add]
    have hunit := hcop.isUnit_of_dvd (by rw [h₀];exact dvd_zero _)
    have hh' := natDegree_eq_zero_of_isUnit hunit
    omega
  have hd' : π₃ (discLin H)^2-4*π₃ (discQuad H)*π₃ (discConst H)≠0 := by
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using (map_ne_zero_iff _ hi₃).mpr hd
  obtain ⟨d,hd⟩ := diff_extend (k:=k) (K:=K)
  obtain ⟨hv,ht⟩ := q.right_const hd hs'
  have hl := diff_live hi hd hpq h₁ h₂ p.slope
  have hfn : V-W≠0 := fun hz => by rw [hz,natDegree_zero] at hf;omega
  obtain ⟨ha,hcap⟩ := disc_cap μ hw
  obtain ⟨M,r,s,hsec⟩ := secant_exists (dc_right hd (discQuad H)) (dc_right hd (discLin H))
    (dc_right hd (discConst H)) hl hv ht ha hd' hcap p.conic q.conic hfn hcop
  have hE := term_cap μ hw (by decide : 7≤1+2*0+3*2)
  have hen : term μ H 0 2≠0 := (map_ne_zero_iff _ hi₃).mpr (part_ne hw hh)
  have ha₀ : π₃ (discQuad H)=term μ H 1 1^2-4*term μ H 0 2*term μ H 2 0 := by
    simp only [term,discQuad,map_mul,map_pow,map_sub,map_ofNat]
  rcases Nat.eq_zero_or_pos (term μ H 0 2).natDegree with hz|hz
  · have hb₀ : π₃ (discLin H)=2*term μ H 1 1*term μ H 0 1-4*term μ H 0 2*term μ H 1 0 := by
      simp only [term,discLin,map_mul,map_pow,map_sub,map_ofNat]
    have hc₀ : π₃ (discConst H)=term μ H 0 1^2-4*term μ H 0 2*term μ H 0 0 := by
      simp only [term,discConst,map_mul,map_pow,map_sub,map_ofNat]
    obtain ⟨hA,hB,hP,hQ',hR⟩ := hsec.small (dc_right hd _) hz hen ha₀ hb₀ hc₀
      p.trace q.trace p.conic p.widthJ q.widthJ p.width q.width hf
    simp only [term,column_width hi] at hz hA hB hP hQ' hR
    exact weight_small hw he hc hz hA hB hP hQ' hR
  have hE' : (term μ H 0 2).natDegree=1 := by omega
  obtain ⟨hA,hB,hP,hQ',hR⟩ := hsec.common (dc_right hd _) hE' (dc_right hd _) hv ha₀
    p.trace q.trace p.equation q.equation hcop
  exact (primitive (K:=K) hw hh hprime he hc hE' hA hB hP hQ' hR).elim

theorem link {V W J L₁ U T : K[X]}
    (p : Side μ 2 P Q H V J U) (q : Side μ 3 R S H W L₁ T) (ψ : K →+* L)
    {m : Form k →+* L} (hm : ψ.comp μ=m) :
    let D := (π₂ Q*π₃ S).map ψ
    (offset P Q R S).map m=D*(V-W).map ψ ∧
    (twin (echo H P Q) Q (echo H R S) S).map m=D^2*(U+T).map ψ := by
  have hv : (offset P Q R S).map μ=(π₂ Q*π₃ S)*(V-W) := by
    simp only [offset,Polynomial.map_sub,Polynomial.map_mul]
    change π₂ P*π₃ S-π₃ R*π₂ Q= _
    rw [p.slope,q.slope];ring
  have ht : (twin (echo H P Q) Q (echo H R S) S).map μ=(π₂ Q*π₃ S)^2*(U+T) := by
    simp only [twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
    change π₂ (echo H P Q)*π₃ S^2+π₃ (echo H R S)*π₂ Q^2= _
    rw [p.value,q.value];ring
  constructor
  · simpa only [Polynomial.map_map,hm,Polynomial.map_mul] using congrArg (Polynomial.map ψ) hv
  · simpa only [Polynomial.map_map,hm,Polynomial.map_mul,Polynomial.map_pow] using congrArg (Polynomial.map ψ) ht

end
section
open Polynomial FormalFlow Vertical Arrow
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def StrongCut (F G : (Form k)[X]) :=
  ∀ (L : Type) [Field L] (m : Form k →+* L), Function.Injective m →
    ∀ x : L, F.map m≠0 → (F.map m).eval x=0 → (G.map m).eval x≠0 →
      F.map m ∣ (Polynomial.X-C x)*G.map m

theorem strong_cut (h : FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H=7) (hh : degreeOf 3 H=2)
    (hprime : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    StrongCut (physicalF σ P Q) (physicalG σ P Q H) := by
  intro L _ m hi x hn hf hg
  let K := FractionRing (Form k)
  let μ := algebraMap (Form k) K
  have hin : Function.Injective μ := IsFractionRing.injective ..
  letI : CharP K 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (μ.comp MvPolynomial.C) from hin.comp (MvPolynomial.C_injective _ _)) _
  let ψ : K →+* L := IsFractionRing.lift hi
  have hm : ψ.comp μ=m := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hi a)
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ ha
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  obtain ⟨V,J,U,p⟩ := solve μ 2 h hw.le he hc hp hq ((map_ne_zero_iff _ (left_injective hin)).mpr hQ)
  obtain ⟨W,L₁,T,q⟩ := solve μ 3 h' hw.le he hc hr hs ((map_ne_zero_iff _ (column_injective hin)).mpr hS)
  obtain ⟨hF,hG⟩ := link p q ψ hm
  change (physicalF σ P Q).map m=_ at hF
  change (physicalG σ P Q H).map m=_ at hG
  rw [hF] at hn hf ⊢
  rw [hG] at hg ⊢
  apply force_cut ψ ((natDegree_sub_le ..).trans (max_le p.width q.width)) _ hn hf hg
  intro htwo hcop
  have hlast := high h h' hw.le hh hprime he hc hQ hq hS hs hpq h₁ h₂ p q htwo hcop
  omega

theorem full_cut (h : FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H=7) (hh : degreeOf 3 H=2)
    (hprime : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    OneCut σ (physicalF σ P Q) (physicalG σ P Q H) := by
  intro L _ _ _ m hi τ hτ hξ hy ht x hn hf hg
  exact strong_cut h hw hh hprime he hc hQ hq hp hpq h₁ h₂ σ hσ ha L m hi x hn hf hg

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cubic.Top
open MvPolynomial Finset
open Grid (Bi)
open QuadTaylor.Euler.Simple
variable {k : Type} [Field k]
set_option maxHeartbeats 150000
/-- The quotient cannot be represented without either label. -/
def Both (D N : Four k) : Prop :=
  ∀ i : Fin 2, ¬ ∃ A B : Bi k,
    degreeOf i A = 0 ∧ degreeOf i B = 0 ∧ B ≠ 0 ∧
    (∀ j, degreeOf j A ≤ 1) ∧ (∀ j, degreeOf j B ≤ 1) ∧
    A * pick D 0 0 = B * pick N 1 0

namespace Axis
variable {d g : Bi k} {i j : Fin 2}

structure FreePair (d g : Bi k) : Prop where
  nonzero : d ≠ 0
  separate : ∀ p, Prime p → p ∣ d → ¬p ∣ g
  active : ∀ i, degreeOf i d = 0 → degreeOf i g ≠ 0





private theorem shift_sum {S : Type} [CommRing S] (x a b r : S) :
    a+x*(b-a) = 1*a+(1+r*1)*(b-a)+(x-1-r)*(0*a+(1+r*0)*(b-a)) := by ring



end Axis
end Aster71.Plane.Cubic.Top
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
open Polynomial
open MvPolynomial (pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "R₀" => MvPolynomial (Fin 4) k
local notation "ip" => (algebraMap K[X] (RatFunc K))
set_option maxHeartbeats 1400000
private theorem split_projection {T F : Type} [CommRing T] [Field F]
    (u : F →+* T) (π : T →+* K) (hp : Function.Surjective π) :
    ∃ s : K →+ T, (∀ x, π (s x) = x) ∧ ∀ y x, s (π (u y) * x) = u y * s x := by
  let _ := u.toAlgebra
  let _ := (π.comp u).toAlgebra
  let f : T →ₗ[F] K :=
    { toFun := π
      map_add' := map_add π
      map_smul' := by
        intro x y
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        exact map_mul π _ _ }
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨s.toAddMonoidHom, fun x => DFunLike.congr_fun hs x, fun y x => ?_⟩
  have he := s.map_smul y x
  rw [Algebra.smul_def, Algebra.smul_def] at he
  exact he

open TrivSqZeroExt in
theorem lift_partial {m : R₀ →+* K} (hm : Function.Injective m) (j : Fin 4) :
    ∃ d : K →+ K, ∀ (p : R₀) (x : K), d (m p * x) = m (pderiv j p) * x + m p * d x := by
  let g : R₀ →+* TrivSqZeroExt K K :=
    { toFun := fun p => ⟨m p, m (pderiv j p)⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := by
        intro x y
        exact TrivSqZeroExt.ext (map_add m x y) (by
          change m (pderiv j (x+y)) = m (pderiv j x) + m (pderiv j y)
          rw [map_add, map_add])
      map_mul' := by
        intro x y
        exact TrivSqZeroExt.ext (map_mul m x y) (by
          change m (pderiv j (x*y)) = m x * m (pderiv j y) + m (pderiv j x) * m y
          rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, add_comm]) }
  have hg (x : nonZeroDivisors R₀) : IsUnit (g x) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff m hm).mpr (mem_nonZeroDivisors_iff_ne_zero.mp x.prop)))
  let u : FractionRing R₀ →+* TrivSqZeroExt K K := IsLocalization.lift hg
  obtain ⟨s, hx, he⟩ := split_projection u (fstHom K K K).toRingHom (fun x => ⟨⟨x,0⟩,rfl⟩)
  refine ⟨(sndHom K K).toAddMonoidHom.comp s, fun p x => ?_⟩
  have h := he (algebraMap R₀ (FractionRing R₀) p) x
  have hu : u (algebraMap R₀ (FractionRing R₀) p) = g p := IsLocalization.lift_eq hg p
  rw [hu] at h
  change s (m p * x) = g p * s x at h
  have hx' : (s x).fst = x := hx x
  change (s (m p * x)).snd = _ + m p * (s x).snd
  rw [h, snd_mul, hx', MulOpposite.smul_eq_mul_unop, add_comm]
  rfl

def act (d : K →+ K) : K[X] →+ K[X] where
  toFun p := AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff p).mapRange d (map_zero d))
  map_zero' := by ext n; change d ((0 : K[X]).coeff n) = _; simp
  map_add' p q := by
    ext n
    rw [coeff_add]
    change d ((p + q).coeff n) = d (p.coeff n) + d (q.coeff n)
    rw [coeff_add, map_add]

theorem act_coeff (d : K →+ K) (p : K[X]) (n : ℕ) :
    (act d p).coeff n = d (p.coeff n) := rfl

variable {m : MvPolynomial (Fin 4) k →+* K} {i j : Fin 4} {d : K →+ K}

theorem act_row (hj : j ≠ i)
    (hd : ∀ (p : R₀) (x : K), d (m p * x) = m (pderiv j p) * x + m p * d x)
    (p : R₀) (q : K[X]) :
    act d (row m i p * q) = row m i (pderiv j p) * q + row m i p * act d q := by
  have hg (u : R₀) (v : K[X]) :
      act d (C (m u) * v) = C (m (pderiv j u)) * v + C (m u) * act d v := by
    ext n
    rw [act_coeff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hd, act_coeff]
  have hx (n : Fin 4) (q : K[X]) :
      act d (row m i (MvPolynomial.X n) * q) =
      row m i (pderiv j (MvPolynomial.X n)) * q + row m i (MvPolynomial.X n) * act d q := by
    by_cases hn : n = i
    · subst n
      simp only [row, MvPolynomial.eval₂Hom_X', ite_true, MvPolynomial.pderiv_X_of_ne hj.symm,
        map_zero, zero_mul, zero_add]
      ext n
      cases n <;> simp [act_coeff]
    · rw [row, MvPolynomial.eval₂Hom_X', ite_eq_right hn, hg]
      by_cases hn' : n = j
      · subst n; simp
      simp [MvPolynomial.pderiv_X_of_ne hn']
  induction p using MvPolynomial.induction_on generalizing q with
  | C x =>
    simp only [row, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hg, MvPolynomial.pderiv_C,
      map_zero]
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy]
    ring
  | mul_X x n hi =>
    rw [MvPolynomial.pderiv_mul, map_mul (row m i), map_add (row m i),
      map_mul (row m i), map_mul (row m i), mul_assoc, hi, hx]
    ring

theorem act_C (d : K →+ K) (x : K) : act d (C x) = C (d x) := by
  ext n
  cases n <;> simp [act_coeff]

private theorem row_degree (hj : j ≠ i)
    (hd : ∀ (p : R₀) (x : K), d (m p * x) = m (pderiv j p) * x + m p * d x)
    (p : R₀) : (row m i (pderiv j p)).natDegree ≤ (row m i p).natDegree := by
  have h := act_row hj hd p (C 1)
  rw [act_C, map_one, mul_one, mul_one, mul_comm _ (C _)] at h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hz := coeff_eq_zero_of_natDegree_lt hn
  have hc := congrArg (fun t : K[X] => t.coeff n) h
  simp only [act_coeff, hz, map_zero, coeff_add, coeff_C_mul, mul_zero, add_zero] at hc
  exact hc.symm

private theorem act_space (hj : j ≠ i)
    (hd : ∀ (p : R₀) (x : K), d (m p * x) = m (pderiv j p) * x + m p * d x)
    {P₀ P₁ P₂ : R₀} {W : Submodule K K[X]}
    (hw : W = Submodule.span K {row m i P₀, row m i P₁, row m i P₂})
    (h₀ : row m i (pderiv j P₀) ∈ W)
    (h₁ : row m i (pderiv j P₁) ∈ W)
    (h₂ : row m i (pderiv j P₂) ∈ W) :
    ∀ s ∈ W, act d s ∈ W := by
  have step (p : R₀) (x : K) (hp : row m i p ∈ W) (hu : row m i (pderiv j p) ∈ W) :
      act d (x • row m i p) ∈ W := by
    rw [smul_eq_C_mul, mul_comm, act_row hj hd, act_C, mul_comm _ (C x), mul_comm _ (C (d x)),
      ← smul_eq_C_mul, ← smul_eq_C_mul]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hp)
  intro s hs
  rw [hw, Submodule.mem_span_triple] at hs
  obtain ⟨x, y, z, rfl⟩ := hs
  rw [map_add, map_add]
  refine W.add_mem (W.add_mem (step _ _ ?_ h₀) (step _ _ ?_ h₁)) (step _ _ ?_ h₂)
  all_goals rw [hw]; exact Submodule.subset_span (by simp)

theorem scaled_of_dvd {a f : K[X]} (ha : a ≠ 0) (h : a ∣ f)
    (hle : f.natDegree ≤ a.natDegree) : ∃ z : K, f = C z * a := by
  obtain ⟨q, rfl⟩ := h
  have hq : q.natDegree = 0 := by
    by_cases hn : q = 0
    · rw [hn, natDegree_zero]
    rw [natDegree_mul ha hn] at hle
    omega
  exact ⟨q.coeff 0, (mul_comm _ _).trans (congrArg (· * a) (eq_C_of_natDegree_eq_zero hq))⟩

private theorem descend_one {a b da db : K[X]} (hc : IsCoprime a b)
    (ha : a ≠ 0) (hab : b.natDegree ≤ a.natDegree) (hd : da.natDegree ≤ a.natDegree)
    {x y z : K} (he : a * db - b * da = C x * a^2 + C y * (a*b) + C z * b^2) :
    da ∈ Submodule.span K {a,b} ∧ db ∈ Submodule.span K {a,b} := by
  have h : b * (da + C z * b) = a * (db - C x*a - C y*b) := by
    calc
      _ = a * db - (a * db - b * da) + C z * b^2 := by ring
      _ = _ := by rw [he]; ring
  have hv : a ∣ da + C z * b := hc.dvd_of_dvd_mul_left ⟨_,h⟩
  obtain ⟨v,hv⟩ := scaled_of_dvd ha hv ((natDegree_add_le ..).trans
    (max_le hd ((natDegree_C_mul_le ..).trans hab)))
  rw [hv, show b * (C v * a) = a * (C v * b) by ring] at h
  refine ⟨Submodule.mem_span_pair.mpr ⟨v,-z,?_⟩, Submodule.mem_span_pair.mpr ⟨x,y+v,?_⟩⟩
  · rw [smul_eq_C_mul, smul_eq_C_mul, map_neg, ← hv]
    ring
  · rw [smul_eq_C_mul, smul_eq_C_mul, map_add]
    have h' := mul_left_cancel₀ ha h
    calc
      _ = C x*a + C y*b + C v*b := by ring
      _ = _ := by rw [h']; ring

private theorem divide_quadratic {a b t : K[X]} (hc : IsCoprime a b)
    (ha : 0 < a.natDegree) (ht : t ∈ Submodule.span K {a^2,a*b,b^2}) (hv : a ∣ t) :
    ∃ x y : K, t = a * (C x * a + C y * b) := by
  obtain ⟨x,y,z,rfl⟩ := Submodule.mem_span_triple.mp ht
  simp only [smul_eq_C_mul] at hv ⊢
  have hd : a ∣ C z * b^2 := (dvd_add_right (show a ∣ C x * a^2 + C y * (a*b) from
    ⟨C x * a + C y * b, by ring⟩)).mp hv
  have hz : C z = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (hc.pow_right.dvd_of_dvd_mul_right hd) hn
    rw [natDegree_C] at hle
    exact ha.not_ge hle
  exact ⟨x,y,by rw [hz]; ring⟩

private theorem const_pair {a b f : K[X]} (hc : IsCoprime a b)
    (ha : a.natDegree = 0) (hb : b.natDegree = 0) (hf : f.natDegree = 0) :
    f ∈ Submodule.span K {a,b} := by
  obtain ⟨x,y,he⟩ := hc.map (constantCoeff : K[X] →+* K)
  have h := congrArg (C : K →+* K[X]) he
  rw [map_add, map_mul, map_mul, map_one] at h
  change C x * C (a.coeff 0) + C y * C (b.coeff 0) = 1 at h
  rw [← eq_C_of_natDegree_eq_zero ha, ← eq_C_of_natDegree_eq_zero hb] at h
  refine Submodule.mem_span_pair.mpr ⟨f.coeff 0 * x, f.coeff 0 * y, ?_⟩
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, mul_assoc, mul_assoc,
    ← mul_add, h, mul_one, ← eq_C_of_natDegree_eq_zero hf]

private theorem tangent_pair {a b da db : K[X]} {W : Submodule K K[X]} {r : RatFunc K}
    (hc : IsCoprime a b) (hr : r ≠ 0) (ha : 0 < a.natDegree)
    (hab : b.natDegree ≤ a.natDegree) (hd : da.natDegree ≤ a.natDegree)
    (D : K[X] → K[X]) (hD : ∀ s ∈ W, D s ∈ W)
    (hA : ∀ q, D (a*q) = da*q + a*D q) (hB : ∀ q, D (b*q) = db*q + b*D q)
    (hs : ∀ s ∈ W, ∃ t ∈ Submodule.span K {a^2, a*b, b^2}, ip s = r*ip t)
    (ht : ∀ t ∈ Submodule.span K {a^2, a*b, b^2}, ∃ s ∈ W, ip s = r*ip t) :
    da ∈ Submodule.span K {a,b} ∧ db ∈ Submodule.span K {a,b} := by
  obtain ⟨p,hp,ep⟩ := ht (a^2) (Submodule.subset_span (by simp))
  obtain ⟨q,hq,eq⟩ := ht (a*b) (Submodule.subset_span (by simp))
  obtain ⟨t,htt,et⟩ := hs _ (hD _ hp)
  obtain ⟨u,hu,eu⟩ := hs _ (hD _ hq)
  have h : b*p = a*q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ep, eq, map_pow, map_mul]
    ring
  have he : db*a^2 + b*t = da*(a*b) + a*u := by
    apply RatFunc.algebraMap_injective K
    apply mul_left_cancel₀ hr
    have e := congrArg D h
    rw [hB, hA] at e
    have e' := congrArg ip e
    simp only [map_add, map_mul, ep, eq, et, eu, map_pow] at e' ⊢
    ring_nf at e' ⊢
    exact e'
  have ht' : a ∣ t := hc.dvd_of_dvd_mul_left ⟨da*b+u-db*a, by
    calc
      _ = (db*a^2 + b*t) - db*a^2 := by ring
      _ = _ := by rw [he]; ring⟩
  obtain ⟨x,y,hxy⟩ := divide_quadratic hc ha htt ht'
  obtain ⟨v,w,z,hvw⟩ := Submodule.mem_span_triple.mp hu
  simp only [smul_eq_C_mul] at hvw
  have hn : a ≠ 0 := by intro h; rw [h, natDegree_zero] at ha; exact Nat.lt_irrefl _ ha
  apply descend_one hc hn hab hd (x:=v) (y:=w-x) (z:=z-y)
  apply mul_left_cancel₀ hn
  rw [map_sub, map_sub]
  calc
    _ = db*a^2 + b*t - da*(a*b) - b*t := by ring
    _ = _ := by rw [he, ← hvw, hxy]; ring

/-- Differential stability descends through a common rational multiple of a quadratic pencil. -/
theorem stream {A B P₀ P₁ P₂ : R₀} {W : Submodule K K[X]} {r : RatFunc K}
    (hm : Function.Injective m) (hj : j ≠ i)
    (hc : IsCoprime (row m i A) (row m i B)) (hr : r ≠ 0)
    (hw : W = Submodule.span K {row m i P₀, row m i P₁, row m i P₂})
    (h₀ : row m i (pderiv j P₀) ∈ W)
    (h₁ : row m i (pderiv j P₁) ∈ W)
    (h₂ : row m i (pderiv j P₂) ∈ W)
    (hs : ∀ s ∈ W, ∃ t ∈ Submodule.span K
      {(row m i A)^2, row m i A * row m i B, (row m i B)^2}, ip s = r*ip t)
    (ht : ∀ t ∈ Submodule.span K {(row m i A)^2, row m i A * row m i B, (row m i B)^2},
      ∃ s ∈ W, ip s = r*ip t) :
    row m i (pderiv j A) ∈ Submodule.span K {row m i A, row m i B} ∧
    row m i (pderiv j B) ∈ Submodule.span K {row m i A, row m i B} := by
  obtain ⟨d, hd⟩ := lift_partial hm j
  have hD := act_space hj hd hw h₀ h₁ h₂
  have hA := row_degree hj hd A
  have hB := row_degree hj hd B
  by_cases hab : (row m i B).natDegree ≤ (row m i A).natDegree
  · rcases Nat.eq_zero_or_pos (row m i A).natDegree with ha|ha
    · have hb := Nat.eq_zero_of_le_zero (hab.trans ha.le)
      exact ⟨const_pair hc ha hb (Nat.eq_zero_of_le_zero (hA.trans ha.le)),
        const_pair hc ha hb (Nat.eq_zero_of_le_zero (hB.trans hb.le))⟩
    exact tangent_pair hc hr ha hab hA (act d) hD (act_row hj hd A) (act_row hj hd B) hs ht
  · have hb := lt_of_not_ge hab
    have flip (a b : K[X]) : ({a^2,a*b,b^2} : Set K[X]) = {b^2,b*a,a^2} := by
      rw [mul_comm b a, Set.insert_comm, Set.pair_comm (a^2), Set.insert_comm]
    rw [flip] at hs ht
    rw [Set.pair_comm]
    exact (tangent_pair hc.symm hr (Nat.zero_le _ |>.trans_lt hb) hb.le hB (act d) hD
      (act_row hj hd B) (act_row hj hd A) hs ht).symm

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
structure Sense (m : Fr4 →+* K) (j : Fin 4) (d : K →+ K) : Prop where
  apply : ∀ p : Fr4, d (m p) = m (pderiv j p)
  prod : ∀ x y : K, d (x*y) = d x*y+x*d y

def Positive (m : Fr4 →+* K) (i : Fin 4) (A B : Fr4) (U : K[X]) : Prop :=
  let r := lift_line U (row m i A) (row m i B)
  r≠0 ∧ ∀ j : Fin 4, j≠0 → ∀ d : K →+ K, Sense m j d →
      (∃ c:K,act d r = C c*r) ∧ (j≠1 → ∃ c:K,act d U = C c*U)

theorem sense_exists {m : Fr4 →+* K} (hm : Function.Injective m)
    (hfrac : ∀ c:K,∃ p q:Fr4,m q≠0 ∧ c=m p/m q) (j : Fin 4) :
    ∃ d : K →+ K, Sense m j d := by
  obtain ⟨f,hf⟩ := lift_partial hm j
  let d : K →+ K := { toFun x := f x - x*f 1
                      map_zero' := by simp
                      map_add' := by intro x y;rw [map_add];ring }
  have hd (p : Fr4) (x : K) : d (m p*x) = m (pderiv j p)*x + m p*d x := by
    change f (m p*x)-_ = _ + _ * (f x - x*f 1)
    rw [hf]; ring
  refine ⟨d, ?_,?_⟩
  · intro p
    have h := hd p 1
    simpa [show d 1 = 0 from by change f 1-1*f 1=0;ring] using h
  · intro x y
    obtain ⟨p,q,hq,hx⟩ := hfrac x
    have hh : m p = m q*x := ((div_eq_iff hq).mp hx.symm).trans (mul_comm _ _)
    have hx₁ := hd q x
    have hx₂ := hd q (x*y)
    rw [←hh] at hx₁
    rw [←mul_assoc,←hh,hd] at hx₂
    have hu := hd p 1
    rw [mul_one,mul_one,show d 1=0 from by change f 1-1*f 1=0; ring,mul_zero,add_zero] at hu
    apply mul_left_cancel₀ hq
    rw [hh] at hx₂
    linear_combination -hx₂ + y*hx₁ - y*hu

variable {m : MvPolynomial (Fin 4) k →+* K} {j i : Fin 4} {d : K →+ K}

theorem Sense.one (h : Sense (k:=k) (K:=K) m j d) : d 1=0 := by
  have := h.prod 1 1
  simpa using this

theorem Sense.act_row (h : Sense (k:=k) (K:=K) m j d) (hi : j≠i) (P : Fr4) :
    act d (row m i P)=row m i (pderiv j P) := by
  have hh := Arrow.act_row (m:=m) (d:=d) hi (fun p x => by rw [h.prod,h.apply]) P 1
  have h₀ : act d 1=0 := by
    rw [←map_one (C : K →+* K[X]),act_C,h.one,map_zero]
  simpa [h₀] using hh

theorem Sense.act_mul (h : Sense (k:=k) (K:=K) m j d) (p q : K[X]) :
    act d (p*q) = act d p*q+p*act d q := by
  ext n
  simp only [act_coeff,coeff_mul,map_sum,h.prod,Finset.sum_add_distrib,coeff_add]

theorem Sense.act_self (h : Sense (k:=k) (K:=K) m j d) (P : Fr4) :
    act d (row m j P)=0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [row,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,act_C,
      h.apply,MvPolynomial.pderiv_C,map_zero,map_zero]
  | add A B ha hb =>
    rw [map_add,map_add,ha,hb,zero_add]
  | mul_X A l ha =>
    rw [map_mul]
    by_cases hx : l=j
    · subst l
      rw [show row m j (xx j)=«X» by rw [row,MvPolynomial.eval₂Hom_X',if_pos rfl]]
      ext n
      cases n with
      | zero => simp [act_coeff]
      | succ n =>
        have he := congrArg (fun G : K[X] => G.coeff n) ha
        rw [act_coeff,coeff_mul_X,coeff_zero]
        exact he
    rw [h.act_mul,ha,zero_mul,zero_add]
    have he : row m j (xx l)=C (m (xx l)) := by
      rw [row,MvPolynomial.eval₂Hom_X',if_neg hx]
    rw [he,act_C,h.apply,MvPolynomial.pderiv_X_of_ne hx,map_zero,map_zero,mul_zero]

end
section
variable {m : MvPolynomial (Fin 4) k →+* K} {j i : Fin 4} {d : K →+ K}
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
structure Shift (d : K →+ K) (f : L →+ L) : Prop where
  poly : ∀ p : K[X], f (ip p) = ip (act d p)
  prod : ∀ x y : L, f (x*y) = f x*y+x*f y

open TrivSqZeroExt in
theorem Sense.shift (h : Sense m j d) : ∃ f : L →+ L, Shift d f := by
  let g : K[X] →+* TrivSqZeroExt L L :=
    { toFun := fun p => ⟨ip p,ip (act d p)⟩
      map_one' := TrivSqZeroExt.ext (map_one ip) (by
        change ip (act d 1)=0
        rw [←map_one (C : K →+* K[X]),act_C,h.one,map_zero,map_zero])
      map_zero' := TrivSqZeroExt.ext (map_zero ip) (by
        change ip (act d 0)=0
        rw [map_zero,map_zero])
      map_add' := fun x y => TrivSqZeroExt.ext (map_add ip x y) (by
        change ip (act d (x+y))=ip (act d x)+ip (act d y)
        rw [map_add,map_add])
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul ip x y) (by
        change ip (act d (x*y))=ip x*ip (act d y)+ip (act d x)*ip y
        rw [h.act_mul,map_add,map_mul,map_mul,add_comm]) }
  have hg (x : nonZeroDivisors K[X]) : IsUnit (g x) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff ip (IsFractionRing.injective ..)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp x.prop)))
  let u : L →+* TrivSqZeroExt L L := IsLocalization.lift hg
  have hu (p : K[X]) : u (ip p) = g p := IsLocalization.lift_eq hg p
  have ht (x : L) : (u x).fst = x := by
    obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (K[X]) x
    change ((fstHom L L L).toRingHom.comp u) (ip p/ip q) = _
    rw [map_div₀,RingHom.comp_apply,RingHom.comp_apply,hu,hu]
    rfl
  let δ := (sndHom L L).toAddMonoidHom.comp u.toAddMonoidHom
  refine ⟨δ, ?_, ?_⟩
  · intro p
    change (u (ip p)).snd = _
    rw [hu]
    rfl
  · intro x y
    change (u (x*y)).snd = (u x).snd*y+x*(u y).snd
    rw [map_mul]
    change (u x).fst*(u y).snd+(u x).snd*(u y).fst = _
    rw [ht,ht,add_comm]


theorem Shift.const {f : RatFunc K →+ RatFunc K} (h : Shift d f) (a : K) : f (cc a)=cc (d a) := by
  rw [←RatFunc.algebraMap_C,←RatFunc.algebraMap_C,h.poly,act_C]

theorem Shift.quot {f : RatFunc K →+ RatFunc K} (h : Shift d f) {x y : L} (hy : y≠0) :
    f (x/y) = (f x*y-x*f y)/y^2 := by
  have he := h.prod (x/y) y
  rw [div_mul_cancel₀ _ hy] at he
  rw [eq_div_iff (pow_ne_zero _ hy)]
  calc
    _ = (f x-(x/y)*f y)*y := by rw [he,add_sub_cancel_right];ring
    _ = _ := by rw [sub_mul,mul_right_comm,div_mul_cancel₀ _ hy]

end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
namespace Positive

def Top (z x : RatFunc K) (a b : K) : Prop :=
  ∃ c d e : K, x * z^2 =
    cc a * z^4 + cc b * z^3 + cc c * z^2 + cc d * z + cc e

def Line (z x : RatFunc K) (a b c : K) : Prop :=
  x = cc b + cc a*z + cc c*z⁻¹

def Speed (z x : RatFunc K) (a b c : K) : Prop :=
  x = cc a * z^2 + cc b * z + cc c

variable {z x y : RatFunc K} {a b c e g h : K}

theorem Top.zero (u : Top z 0 a b) (hz : ¬IsAlgebraic K z) :
    a=0 ∧ b=0 := by
  obtain ⟨c,d,e,he⟩ := u
  let P := C a*«X»^4+C b*«X»^3+C c*«X»^2+C d*«X»+C e
  have hzP : P=0 := by
    by_contra h
    refine hz ⟨P,h,?_⟩
    rw [zero_mul] at he
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    rw [RatFunc.algebraMap_eq_C]
    exact he.symm
  have ha := congrArg (fun p:K[X] => p.coeff 4) hzP
  have hb := congrArg (fun p:K[X] => p.coeff 3) hzP
  simp [P,coeff_C_mul_X_pow,coeff_C_mul] at ha hb
  exact ⟨ha,hb⟩

theorem Top.add (u : Top z x a b) (v : Top z y e g) :
    Top z (x+y) (a+e) (b+g) := by
  obtain ⟨i,j,k,hi⟩ := u
  obtain ⟨i',j',k',hi'⟩ := v
  refine ⟨i+i',j+j',k+k',?_⟩
  rw [add_mul,hi,hi']
  simp only [map_add]
  ring

theorem Top.sub (u : Top z x a b) (v : Top z y e g) :
    Top z (x-y) (a-e) (b-g) := by
  obtain ⟨i,j,k,hi⟩ := u
  obtain ⟨i',j',k',hi'⟩ := v
  refine ⟨i-i',j-j',k-k',?_⟩
  rw [sub_mul,hi,hi']
  simp only [map_sub]
  ring

theorem Top.scale (u : Top z x a b) (v : K) :
    Top z (cc v * x) (v*a) (v*b) := by
  obtain ⟨i,j,k,hi⟩ := u
  refine ⟨v*i,v*j,v*k,?_⟩
  rw [mul_assoc,hi]
  simp only [map_mul]
  ring

theorem const (z : RatFunc K) (a : K) : Top z (cc a) 0 0 :=
  ⟨a,0,0,by simp⟩

theorem Line.top (u : Line z x a b c) (hz : z≠0) : Top z x 0 a := by
  unfold Line at u
  rw [u]
  refine ⟨b,c,0,?_⟩
  simp only [map_zero]
  field_simp
  ring

theorem Line.prod (u : Line z x a b c) (v : Line z y e g h) (hz : z≠0) :
    Top z (x*y) (a*e) (a*g+b*e) := by
  unfold Line at u v
  rw [u,v]
  refine ⟨a*h+c*e+b*g,b*h+c*g,c*h,?_⟩
  simp only [map_mul,map_add]
  field_simp
  ring

theorem Line.shift {d : K→+K} {f : RatFunc K→+RatFunc K}
    (u : Line z x a b c) (hf : Shift d f) (v : Speed z (f z) e g h) (hz : z≠0) :
    Top z (f x) (a*e) (d a + a*g) := by
  unfold Line at u
  unfold Speed at v
  have hi : f 1 = 0 := by have := hf.prod 1 1; simpa using this
  rw [u,← one_div z]
  simp only [map_add,hf.prod,hf.const,hf.quot hz,hi,v]
  refine ⟨d b + a*h - c*e,d c-c*g,-c*h,?_⟩
  simp only [map_add,map_sub,map_neg,map_mul]
  field_simp
  ring

end Positive

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler.Free
section
open MvPolynomial Finset
open Simple (PairPoly)
variable {k ι : Type} [Field k]
set_option maxHeartbeats 400000
/-- A finite list of linear denominators, nonzero at each label. -/
structure Table (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 2 → k
  J : Finset ℕ
  factor : ℕ → PairPoly k
  width : ∀ j∈J, ∀ i, degreeOf i (factor j) ≤ 1
  live : ∀ z∈labels, ∀ j∈J, eval (x z) (factor j) ≠ 0

def full (n j : ℕ) := n / j
def deferAt (m n j : ℕ) := if j=m then 0 else n/j

theorem deferAt_lt {m n : ℕ} (hn : n<m) : deferAt m n = full n := by
  funext j
  by_cases h : j=m
  · subst j; simp [deferAt,full,Nat.div_eq_of_lt hn]
  · simp [deferAt,full,h]

theorem deferAt_add (m r s : ℕ) : deferAt m r + deferAt m s ≤ deferAt m (r+s) := by
  intro j
  simp only [Pi.add_apply,deferAt]
  split
  · simp
  · exact Nat.div_add_div_le_add_div

theorem full_mono {r s : ℕ} (h : r≤s) : full r ≤ full s :=
  fun _ => Nat.div_le_div_right h

theorem split_factor {n : ℕ} (hn : 0<n) :
    full n = deferAt n n + (fun j => if j=n then 1 else 0) := by
  funext j
  by_cases h : j=n
  · subst j; simp [deferAt,full,Nat.div_self hn]
  · simp [deferAt,full,h]

namespace Table
variable (t : Table ι k)

def bill (a : ℕ → ℕ) := ∑ j∈t.J, a j
def den (a : ℕ → ℕ) := ∏ j∈t.J, t.factor j ^ a j

theorem bill_add (a b : ℕ → ℕ) : t.bill (a+b) = t.bill a + t.bill b := by
  simp only [bill,Pi.add_apply,Finset.sum_add_distrib]

theorem den_add (a b : ℕ → ℕ) : t.den (a+b) = t.den a * t.den b := by
  simp only [den,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem bill_full {n : ℕ} (hn : 0<n) (hj : n ∈ t.J) :
    t.bill (full n) = t.bill (deferAt n n) + 1 := by
  rw [split_factor hn,bill_add]
  simp only [bill,Finset.sum_ite_eq',hj,ite_true]

theorem den_full {n : ℕ} (hn : 0<n) (hj : n ∈ t.J) :
    t.den (full n) = t.den (deferAt n n) * t.factor n := by
  rw [split_factor hn,den_add]
  congr 1
  unfold den
  rw [Finset.prod_eq_single_of_mem n hj]
  · simp
  · intro j _ h; simp [h]

theorem degree_den (a : ℕ → ℕ) (i : Fin 2) : degreeOf i (t.den a) ≤ t.bill a := by
  refine (degreeOf_prod_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  exact (degreeOf_pow_le ..).trans (by simpa using Nat.mul_le_mul_left (a j) (t.width j hj i))

theorem den_ne (a : ℕ → ℕ) (z : ι) (hz : z ∈ t.labels) :
    eval (t.x z) (t.den a) ≠ 0 := by
  rw [den,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => by rw [map_pow]; exact pow_ne_zero _ (t.live z hz j hj))

def Can (a : ℕ → ℕ) (F : ι → k) : Prop :=
  ∃ P : PairPoly k, (∀ i, degreeOf i P ≤ t.bill a) ∧
    ∀ z ∈ t.labels, eval (t.x z) P = eval (t.x z) (t.den a) * F z

theorem const (a : ℕ → ℕ) (c : k) : t.Can a (fun _ => c) := by
  refine ⟨C c*t.den a,fun i => (degreeOf_C_mul_le ..).trans (t.degree_den a i),?_⟩
  intro z _
  rw [map_mul,eval_C,mul_comm]

theorem zero (a : ℕ → ℕ) : t.Can a (fun _ => 0) := t.const a 0

variable {t} {a b : ℕ → ℕ} {F G : ι → k}

theorem Can.like (h : t.Can a F) (he : ∀ z ∈ t.labels, G z=F z) : t.Can a G := by
  obtain ⟨P,hP,hv⟩ := h
  exact ⟨P,hP,fun z hz => by rw [he z hz,hv z hz]⟩

theorem Can.mul (h : t.Can a F) (g : t.Can b G) :
    t.Can (a+b) (fun z => F z * G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P*Q,fun i => (degreeOf_mul_le ..).trans ?_,?_⟩
  · rw [bill_add]
    exact Nat.add_le_add (hP i) (hQ i)
  · intro z hz
    rw [den_add,map_mul,map_mul,hv z hz,hw z hz]
    ring

theorem Can.raise (h : t.Can a F) (ha : a ≤ b) : t.Can b F := by
  have hm := h.mul (t.const (b-a) 1)
  rw [show a+(b-a)=b by funext j; exact Nat.add_sub_of_le (ha j)] at hm
  simpa only [mul_one] using hm

theorem Can.scale (h : t.Can a F) (x : k) : t.Can a (fun z => F z*x) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨C x*P,fun i => (degreeOf_C_mul_le ..).trans (hP i),?_⟩
  intro z hz
  rw [map_mul,eval_C,hv z hz]
  ring

theorem Can.add (h : t.Can a F) (g : t.Can a G) :
    t.Can a (fun z => F z + G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P+Q,fun i => (degreeOf_add_le ..).trans (max_le (hP i) (hQ i)),?_⟩
  intro z hz
  rw [map_add,hv z hz,hw z hz,mul_add]

theorem can_sum {α : Type} {s : Finset α} {F : α → ι → k}
    (h : ∀ j∈s, t.Can a (F j)) : t.Can a (fun z => ∑ j∈s, F j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Can.divide {n : ℕ} (h : t.Can (deferAt n n) F) (hn : 0<n) (hj : n ∈ t.J)
    {U : PairPoly k} (hu : ∀ i, degreeOf i U ≤ 1) :
    t.Can (full n) (fun z => eval (t.x z) U * F z / eval (t.x z) (t.factor n)) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨P*U,fun i => (degreeOf_mul_le ..).trans ?_,?_⟩
  · rw [bill_full t hn hj]
    exact Nat.add_le_add (hP i) (hu i)
  · intro z hz
    have hne := t.live z hz n hj
    rw [map_mul,hv z hz,den_full t hn hj,map_mul,mul_assoc _ (eval (t.x z) (t.factor n)) _,
        mul_div_cancel₀ _ hne]
    ring

end Table
end
section
open Finset MvPolynomial
open Simple
section
set_option maxHeartbeats 360000
namespace Table
variable {k ι : Type} [Field k]
structure Series (c : Table ι k) (b r : ℕ) (F : ι → Polynomial k) : Prop where
  low : ∀ n < r, ∀ z∈c.labels, (F z).coeff n = 0
  fits : ∀ n < r+b, c.Can (deferAt (b+1) n) (fun z => (F z).coeff n)

variable {c : Table ι k} {r s b : ℕ} {F G : ι → Polynomial k}

theorem Series.theta (h : c.Series b r F) :
    c.Series b r (fun z => Euler.theta (F z)) := by
  constructor
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : c.Series b r F) (g : c.Series b s G) :
    c.Series b (r+s) (fun z => F z * G z) := by
  constructor
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    · rw [g.low _ (by omega : u.2<s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (c.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (c.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  exact hp.raise (by rw [←he]; exact deferAt_add (b+1) u.1 u.2)

theorem X_series (c : Table ι k) (b : ℕ) : c.Series b 1 (fun _ => Polynomial.X) := by
  constructor
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n≤0)]
    simp
  · intro n hn
    exact c.const _ ((Polynomial.X:Polynomial k).coeff n)

theorem Series.pow (h : c.Series b 1 F) (m : ℕ) :
    c.Series b m (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      c.const _ ((1:Polynomial k).coeff n)⟩
  | succ j ih => simpa only [pow_succ] using ih.prod h


theorem Series.product (h : c.Series b 1 F) (u : Idx) :
    c.Series b (ar u + br u + cr u)
      (fun z => Simple.product (ar u) (br u) (cr u) (F z)) :=
  ((X_series c b).pow (ar u) |>.prod (h.pow (br u))).prod (h.theta.pow (cr u))

end Table

variable {k ι : Type} [Field k]
open Polynomial in
theorem coefficient_formula {D N : Four k} {f : Polynomial k} {s t : k}
    (h₀ : pick N 0 0 = 0)
    (he : Polynomial.X^132187 ∣ applyTo f s t D * theta f - applyTo f s t N)
    (n : ℕ) (hn : n ≤ 132162) :
    ((n:k)*MvPolynomial.eval ![s,t] (pick D 0 0) - MvPolynomial.eval ![s,t] (pick N 0 1)) *
        f.coeff n =
      MvPolynomial.eval ![s,t] (pick N 1 0) * (Polynomial.X : Polynomial k).coeff n +
        ∑ u∈rest D N, MvPolynomial.eval ![s,t] (coeffR D N u) *
          (Simple.product (ar u) (br u) (cr u) f).coeff n := by
  have hh := total D N f s t
  rw [decomp,Finset.sum_union (Simple.separate D N)] at hh
  have lin : ∑ u∈linearSet, item D N f s t u =
      Polynomial.C (MvPolynomial.eval ![s,t] (pick N 1 0)) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval ![s,t] (pick N 0 1)) * f -
      Polynomial.C (MvPolynomial.eval ![s,t] (pick D 0 0)) * theta f := by
    simp [linearSet,item,coeffR,ar,br,cr,Simple.product,euler,theta,h₀]
    <;> ring
  rw [lin] at hh
  conv_rhs at hh => rw [← neg_sub]
  have hz := Polynomial.X_pow_dvd_iff.mp he n (by omega)
  have hs := congrArg (fun H : Polynomial k => H.coeff n) hh
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_neg,theta_coeff,hz,neg_zero,Polynomial.finsetSum_coeff] at hs
  simp only [item,Polynomial.coeff_C_mul] at hs
  linear_combination -hs
end
section
variable {k ι : Type} [Field k]
set_option maxHeartbeats 500000
private def levels := (Finset.range 132163).erase 0
private theorem mem_levels {j : ℕ} : j ∈ levels ↔ 1≤j ∧ j≤132162 := by
  rw [levels, mem_erase, mem_range]
  omega

private theorem harmonic (n : ℕ) (hn : n≤132162) :
    ∑ j ∈ levels, full n j ≤ 13*n := by
  have h (j : ℕ) : full n j = (if j=1 then n else 0) + Koala29.Harmonic.weight j n := by
    rcases j with _ | (_ | j)
    · simp [full,Koala29.Harmonic.weight]
    · simp [full,Koala29.Harmonic.weight]
    · simp [full,Koala29.Harmonic.weight]
  apply (Finset.sum_le_sum_of_subset (Finset.erase_subset (0:ℕ) (Finset.range 132163))
    (f:=fun j => full n j)).trans
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (show 1∈Finset.range 132163 from Finset.mem_range.mpr Dp)]
  have hle := Koala29.Harmonic.cost_le hn
  change n + Koala29.Harmonic.cost n ≤ _
  omega

theorem solve (t : Table ι k) (δ : ι → Polynomial k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hz : ∀ z∈t.labels, (δ z).coeff 0 = 0)
    (hj : ∀ n : ℕ, 1≤n → n≤132162 → n∈t.J)
    (he : ∀ z∈t.labels, ∀ n : ℕ, 1≤n → n≤132162 →
      eval (t.x z) (t.factor n) * (δ z).coeff n =
        eval (t.x z) (pick N 1 0) * (Polynomial.X : Polynomial k).coeff n +
        ∑ u∈rest D N, eval (t.x z) (coeffR D N u) *
          (Simple.product (ar u) (br u) (cr u) (δ z)).coeff n)
    (n : ℕ) (hn : n ≤ 132162) : t.Can (full n) (fun z => (δ z).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hzero : n=0
    · subst n
      exact (t.zero _).like hz
    have hp : 0<n := Nat.pos_of_ne_zero hzero
    have hm := hj n hp hn
    have hser : t.Series (n-1) 1 δ := by
      constructor
      · intro i hi
        rw [show i=0 by omega]
        exact hz
      intro i hi
      rw [Nat.sub_add_cancel hp,deferAt_lt (by omega : i<n)]
      exact ih i (by omega) (by omega)
    have hx := (t.const (deferAt n n) ((Polynomial.X : Polynomial k).coeff n)).divide hp hm
      (pick_bound hN 1 0)
    have hrest : t.Can (full n) (fun z =>
        ∑ u∈rest D N, eval (t.x z) (coeffR D N u) *
          (Simple.product (ar u) (br u) (cr u) (δ z)).coeff n / eval (t.x z) (t.factor n)) := by
      apply Table.can_sum (F:=fun u z => eval (t.x z) (coeffR D N u) *
        (Simple.product (ar u) (br u) (cr u) (δ z)).coeff n / eval (t.x z) (t.factor n))
      intro u hu
      obtain ⟨h₁,h₂⟩ := rest_bound hd hN u hu
      have hs := (hser.product u).fits n (by omega)
      rw [Nat.sub_add_cancel hp] at hs
      exact hs.divide hp hm h₂
    apply (hx.add hrest).like
    intro z hz'
    rw [← Finset.sum_div, ← add_div, ← he z hz' n hp hn, mul_div_cancel_left₀ _ (t.live z hz' n hm)]

variable {Γ : Finset ι} {S T : ι → k} {δ : ι → Polynomial k} {D N : Four k}

def Covers (Γ : Finset ι) (S T : ι → k) (δ : ι → Polynomial k) : Prop :=
  ∀ n ≤ 132162, ∃ (W : PairPoly k) (P : ℕ → PairPoly k),
    (∀ i, degreeOf i W ≤ 13*n) ∧ (∀ j≤n, ∀ i, degreeOf i (P j) ≤ 13*n) ∧
    ∀ z∈Γ, eval ![S z,T z] W ≠ 0 ∧ ∀ j≤n,
      eval ![S z,T z] (P j) = eval ![S z,T z] W * (δ z).coeff j

theorem build (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (h₀ : pick N 0 0 = 0)
    (hz : ∀ z∈Γ, (δ z).coeff 0 = 0)
    (he : ∀ z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hreg : ∀ z∈Γ, ∀ j : ℕ, 1≤j → j≤132162 →
      (j:k)*eval ![S z,T z] (pick D 0 0) - eval ![S z,T z] (pick N 0 1) ≠ 0) :
    Covers Γ S T δ := by
  classical
  let f (j : ℕ) := C (j:k)*pick D 0 0 - pick N 0 1
  have hw (j : ℕ) (i : Fin 2) : degreeOf i (f j) ≤ 1 :=
    (degreeOf_sub_le ..).trans (max_le ((degreeOf_C_mul_le ..).trans (pick_bound hd _ _ i))
      (pick_bound hn _ _ i))
  have hval (z : ι) (j : ℕ) : eval ![S z,T z] (f j) =
      (j:k)*eval ![S z,T z] (pick D 0 0) - eval ![S z,T z] (pick N 0 1) := by
    dsimp only [f]
    rw [map_sub,map_mul,eval_C]
  let t : Table ι k := ⟨Γ, fun z => ![S z,T z], levels, f, fun j _ => hw j,
    fun z hz j hj => by rw [hval];exact hreg z hz j (mem_levels.mp hj).1 (mem_levels.mp hj).2⟩
  have ht := solve t δ D N hd hn hz (fun n hp h => mem_levels.mpr ⟨hp,h⟩)
    (fun z hz n _ h => by
      change eval ![S z,T z] (f n) * (δ z).coeff n = _
      rw [hval]; exact coefficient_formula h₀ (he z hz) n h)
  intro n h
  have hb : t.bill (full n) ≤ 13*n := harmonic n h
  have fit (j : ℕ) (hj : j≤n) : t.Can (full n) (fun z => (δ z).coeff j) :=
    (ht j (hj.trans h)).raise (full_mono hj)
  unfold Table.Can at fit
  choose! P hP hvalP using fit
  exact ⟨t.den (full n),P,fun i => (t.degree_den _ i).trans hb,
    fun j hj i => (hP j hj i).trans hb,fun z hz =>
      ⟨t.den_ne _ z hz,fun j hj => hvalP j hj z hz⟩⟩

end
end
end Aster71.Plane.QuadTaylor.Euler.Free
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option linter.all false
open Polynomial
open scoped Classical
variable {k K : Type} [Field k] [Field K]
set_option maxHeartbeats 900000
/-- An independent tuple admits a nonsingular evaluation matrix on any infinite subfield. -/
private theorem loom_minor [Infinite k] (κ : k →+* K) {n : ℕ}
    (T : Fin n → Polynomial K) (h : LinearIndependent K T) :
    ∃ z : Fin n → k, (Matrix.of fun a b => (T a).eval (κ (z b))).det ≠ 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, by rw [Matrix.det_fin_zero]; exact one_ne_zero⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (T ∘ Fin.succ) (h.comp Fin.succ (Fin.succ_injective n))
    let B : Matrix (Fin (n+1)) (Fin n) K := Matrix.of fun a b => (T a).eval (κ (z b))
    let c : Fin (n+1) → K := fun i => (-1)^i.val * (B.submatrix i.succAbove id).det
    by_contra! bad
    have hv : ∑ i, c i • T i = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective κ.injective).mono ?_
      rintro _ ⟨x,rfl⟩
      rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,eval_finsetSum]
      have he := bad (Fin.cons x z)
      rw [Matrix.det_succ_column_zero] at he
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
      have hm : ((Matrix.of fun a b => (T a).eval (κ ((Fin.cons x z : Fin (n+1) → k) b))).submatrix
          i.succAbove Fin.succ) = B.submatrix i.succAbove id := by
        ext a b
        simp [B]
      rw [hm,smul_eq_C_mul,eval_mul,eval_C,Matrix.of_apply,Fin.cons_zero]
      exact mul_right_comm _ _ _
    have he := Fintype.linearIndependent_iff.mp h c hv 0
    apply hz
    simpa [c,B,Matrix.submatrix,Function.comp_def] using he

/-- Vanishing of four-row minors forces the whole family into one space of dimension at most three. -/
theorem loom_rank [Infinite k] (κ : k →+* K) (S : Set (Polynomial K))
    (h : ∀ T : Fin 4 → Polynomial K, (∀ a, T a ∈ S) → ∀ z : Fin 4 → k,
      (Matrix.of fun a b => (T a).eval (κ (z b))).det = 0) :
    ∃ W : Submodule K (Polynomial K), Module.Finite K W ∧ Module.finrank K W ≤ 3 ∧
      ∀ t ∈ S, t ∈ W := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent K S
  have hn : ∀ e : Fin 4 ↪ b, False := by
    intro e
    obtain ⟨z,hz⟩ := loom_minor κ _ (hi.comp e e.injective)
    exact hz (h _ (fun a => hb (e a).property) z)
  haveI : Finite b := by
    by_contra! hh
    exact hn ⟨fun i => Infinite.natEmbedding b i.val,
      (Infinite.natEmbedding b).injective.comp Fin.val_injective⟩
  letI := Fintype.ofFinite b
  refine ⟨Submodule.span K b,Module.Finite.span_of_finite K (Set.toFinite b),
    (finrank_span_le_card b).trans ?_,fun t ht => ?_⟩
  · rw [Set.toFinset_card]
    by_contra! H
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 4) (β:=b)
      (by rw [Fintype.card_fin];omega)
    exact hn e
  · rw [he]
    exact Submodule.subset_span ht

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Loom
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L]
local notation "pc" => Polynomial.C
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
private def liftTime : Polynomial k →+* Form k := Polynomial.eval₂RingHom C («X» 0)

private theorem time_at (w : Fin 4 → k) (p : Polynomial k) :
    eval w (liftTime p) = p.eval (w 0) := by
  suffices (eval w).comp liftTime = Polynomial.evalRingHom (w 0) from
    DFunLike.congr_fun this p
  ext a <;> simp [liftTime]

private theorem diff_time (j : Fin 4) (p : Polynomial k) :
    pderiv j (liftTime p) = if j=0 then liftTime p.derivative else 0 := by
  induction p using Polynomial.induction_on with
  | C a => simp [liftTime,pderiv_C]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,map_add]
    split <;> simp
  | monomial n a ih =>
    have hx : liftTime (Polynomial.X : Polynomial k) = «X» 0 := by simp [liftTime]
    rw [pow_succ,←mul_assoc,map_mul,pderiv_mul,ih,Polynomial.derivative_mul (g:=Polynomial.X),
      Polynomial.derivative_X,mul_one,map_add,map_mul liftTime _ Polynomial.X,hx]
    by_cases h : j = 0
    · subst j
      simp
    simp [h,Ne.symm h]

private def line (i : Fin 4) (q : ℕ) (R : ℕ → Polynomial k) : Form k :=
  ∑ t ∈ range q, liftTime (R t) * «X» i ^ t

private theorem diff_line (i j : Fin 4) (h : j ≠ i) (q : ℕ) (R : ℕ → Polynomial k) :
    pderiv j (line i q R) = if j=0 then line i q (fun t => (R t).derivative) else 0 := by
  unfold line
  simp only [map_sum,pderiv_mul,diff_time,pderiv_pow,pderiv_X_of_ne h.symm,mul_zero,add_zero]
  split <;> simp_all

/-- Affine samples realize arbitrary values and first derivatives at the chosen point. -/
private theorem line_eq [Infinite k] (i : Fin 4) (v : k) (q A B : ℕ)
    (R : ℕ → ℕ → ℕ → Polynomial k) (P : Form k)
    (hs : ∀ z «Y», sample z «Y» P = ∑ a ∈ range (A+1), ∑ b ∈ range (B+1),
      ∑ t ∈ range q, R a b t * «Y»^a * «Y».derivative^b * (pc z)^t) :
    loom i v P = ∑ a ∈ range (A+1), ∑ b ∈ range (B+1),
      line i q (R a b) * «X» 1 ^ a * C v ^ b := by
  apply MvPolynomial.funext
  intro w
  let «Y» : Polynomial k := pc (w 1) + pc v * (Polynomial.X - pc (w 0))
  have hy : «Y».eval (w 0) = w 1 := by simp [«Y»]
  have hd : «Y».derivative = pc v := by simp [«Y»]
  have he : (eval w).comp (loom i v) =
      (Polynomial.evalRingHom (w 0)).comp (sample (w i) «Y») := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [loom]
    intro j
    fin_cases j <;> simp [loom,point,hy,hd]
  rw [←RingHom.comp_apply,he,RingHom.comp_apply,hs]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_pow,hy,hd,Polynomial.eval_C,line,map_sum,map_mul,map_pow,eval_X,eval_C,
    time_at,Finset.sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun t _ => ?_
  ring


/-- The four test values of a fixed row. -/
def scan (κ : k →+* L) (w : Fin 4 → k) (i : Fin 4) (z : Fin 4 → k) :
    Form k →+* (Fin 4 → L) :=
  RingHom.pi fun b => κ.comp (eval (Function.update w i (z b)))

def test (κ : k →+* L) (z : Fin 4 → k) (T : Polynomial L) : Fin 4 → L :=
  fun b => T.eval (κ (z b))

def plane (κ : k →+* L) (z : Fin 4 → k) (A B : Polynomial L) :
    Submodule L (Fin 4 → L) :=
  Submodule.span L (Set.range ![test κ z (A^2),test κ z (A*B),test κ z (B^2)])

theorem plane_finite (κ : k →+* L) (z : Fin 4 → k) (A B : Polynomial L) :
    Module.Finite L (plane κ z A B) :=
  Module.Finite.span_of_finite L (Set.finite_range _)

theorem plane_rank (κ : k →+* L) (z : Fin 4 → k) (A B : Polynomial L) :
    Module.finrank L (plane κ z A B) ≤ 3 :=
  (finrank_range_le_card (R:=L) ![test κ z (A^2),test κ z (A*B),test κ z (B^2)]).trans
    (Fintype.card_fin 3).le

private theorem test_pencil (κ : k →+* L) (z : Fin 4 → k) {A B T : Polynomial L}
    (h : Quad.Pencil A B T) :
    test κ z T ∈ plane κ z A B := by
  obtain ⟨a,b,c,rfl⟩ := h
  let W := plane κ z A B
  have h₀ : test κ z (A^2) ∈ W := Submodule.subset_span ⟨0,rfl⟩
  have h₁ : test κ z (A*B) ∈ W := Submodule.subset_span ⟨1,rfl⟩
  have h₂ : test κ z (B^2) ∈ W := Submodule.subset_span ⟨2,rfl⟩
  have he : test κ z (pc a*A^2+pc b*A*B+pc c*B^2) =
      a • test κ z (A^2) + b • test κ z (A*B) + c • test κ z (B^2) := by
    ext t
    simp [test,mul_assoc]
  rw [he]
  exact W.add_mem (W.add_mem (W.smul_mem _ h₀) (W.smul_mem _ h₁)) (W.smul_mem _ h₂)

private theorem scan_line (κ : k →+* L) (w : Fin 4 → k) (i : Fin 4)
    (hi : (0 : Fin 4) ≠ i) (z : Fin 4 → k) (q : ℕ) (R : ℕ → Polynomial k) :
    scan κ w i z (line i q R) =
      test κ z ((∑ t ∈ range q, pc ((R t).eval (w 0)) * Polynomial.X^t).map κ) := by
  ext b
  change κ (eval (Function.update w i (z b)) (line i q R)) = _
  simp only [line,map_sum,map_mul,map_pow,eval_X,time_at,Function.update_self,
    Function.update_of_ne hi,test,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private def Good (s : Form k →+* (Fin 4 → L)) (i : Fin 4)
    (W : Submodule L (Fin 4 → L)) (F : Form k) : Prop :=
  s F ∈ W ∧ ∀ j : Fin 4, j ≠ i → s (pderiv j F) ∈ W

private theorem good_sum {s : Form k →+* (Fin 4 → L)} {i : Fin 4}
    {W : Submodule L (Fin 4 → L)} {T : Finset ℕ} {f : ℕ → Form k}
    (h : ∀ a ∈ T, Good s i W (f a)) :
    Good s i W (∑ a ∈ T, f a) := by
  constructor
  · rw [map_sum]
    exact W.sum_mem fun a ha => (h a ha).1
  intro j hj
  rw [map_sum,map_sum]
  exact W.sum_mem fun a ha => (h a ha).2 j hj

private theorem good_mul {s : Form k →+* (Fin 4 → L)} {i : Fin 4}
    {W : Submodule L (Fin 4 → L)} {F : Form k} (h : Good s i W F)
    (G : Form k) (hg : ∃ c : L, s G = fun _ => c)
    (hd : ∀ j, ∃ c : L, s (pderiv j G) = fun _ => c) :
    Good s i W (F * G) := by
  have close (u : Fin 4 → L) (hu : u ∈ W) (c : L) : u * (fun _ => c) ∈ W := by
    rw [mul_comm]
    exact W.smul_mem c hu
  obtain ⟨c,hc⟩ := hg
  constructor
  · rw [map_mul,hc]
    exact close _ h.1 c
  intro j hj
  obtain ⟨d,hd⟩ := hd j
  rw [pderiv_mul,map_add,map_mul,map_mul,hc,hd]
  exact W.add_mem (close _ (h.2 j hj) c) (close _ h.1 d)

theorem scan_rows [Infinite k] (κ : k →+* L) (w : Fin 4 → k) (i : Fin 4)
    (hi : i=2 ∨ i=3) (z : Fin 4 → k) {A B : Polynomial L} {P : Form k}
    (h : PencilRows κ (w 0) A B P) (v : k) :
    scan κ w i z (loom i v P) ∈ plane κ z A B ∧
    ∀ j : Fin 4, j ≠ i → scan κ w i z (pderiv j (loom i v P)) ∈ plane κ z A B := by
  obtain ⟨R,hs,hp⟩ := h
  have hi₀ : (0 : Fin 4) ≠ i := by omega
  have hi₁ : (1 : Fin 4) ≠ i := by omega
  change Good (scan κ w i z) i (plane κ z A B) (loom i v P)
  rw [line_eq i v 360 85 30 R P hs]
  refine good_sum fun a ha => good_sum fun b hb => ?_
  have hline : Good (scan κ w i z) i (plane κ z A B) (line i 360 (R a b)) := by
    have hh := hp a (mem_range.mp ha) b (mem_range.mp hb)
    constructor
    · rw [scan_line κ w i hi₀]
      exact test_pencil κ z (by simpa only [Polynomial.taylor_coeff_zero] using hh 0 Dp)
    intro j hj
    rw [diff_line i j hj]
    split
    · rw [scan_line κ w i hi₀]
      exact test_pencil κ z (by simpa only [Polynomial.taylor_coeff_one] using hh 1 Dp)
    rw [map_zero]
    exact Submodule.zero_mem _
  refine good_mul (good_mul hline _ ?_ ?_) _ ?_ ?_
  · refine ⟨κ (w 1 ^ a),?_⟩
    ext t
    simp [scan,hi₁]
  · intro j
    refine ⟨κ (eval w (pderiv j («X» 1 ^ a))),?_⟩
    ext t
    by_cases he : j=1
    · subst j; simp [scan,hi₁,pderiv_pow]
    simp [scan,hi₁,pderiv_pow,he,Ne.symm he]
  · refine ⟨κ (v^b),?_⟩
    ext t
    simp [scan]
  intro j
  refine ⟨0,?_⟩
  ext t
  simp [pderiv_pow,pderiv_C]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Loom
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option linter.all false
open MvPolynomial Loom
open scoped Classical
variable {k K : Type} [Field k] [Field K] {P Q : Form k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace Loom

private def fixAt (i : Fin 4) (x : k) : Form k →+* Form k :=
  eval₂Hom C (Function.update «X» i (C x))

private theorem fixAt_eval (w : Fin 4 → k) (i : Fin 4) (x : k) (T : Form k) :
    eval w (fixAt i x T) = eval (Function.update w i x) T := by
  suffices (eval w).comp (fixAt i x) = eval (Function.update w i x) from
    DFunLike.congr_fun this T
  apply MvPolynomial.ringHom_ext
  · intro c; simp [fixAt]
  intro j
  by_cases h : j=i
  · subst j; simp [fixAt]
  simp [fixAt,h]

private theorem fixAt_row (m : Form k →+* K) (i : Fin 4) (x : k) (T : Form k) :
    m (fixAt i x T) = (row m i T).eval (m (C x)) := by
  suffices m.comp (fixAt i x) = (Polynomial.evalRingHom (m (C x))).comp (row m i) from
    DFunLike.congr_fun this T
  apply MvPolynomial.ringHom_ext
  · intro c; simp [fixAt,row]
  intro j
  by_cases h : j=i
  · subst j; simp [fixAt,row]
  simp [fixAt,row,h]

private theorem scan_rank [Infinite k] (m : Form k →+* K) (i : Fin 4) (S : Set (Form k))
    (h : ∀ w z : Fin 4 → k, ∃ (L : Type) (_ : Field L) (κ : k →+* L)
      (W : Submodule L (Fin 4 → L)), Module.Finite L W ∧ Module.finrank L W ≤ 3 ∧
        ∀ T ∈ S, scan κ w i z T ∈ W) :
    ∃ W : Submodule K (Polynomial K), Module.Finite K W ∧ Module.finrank K W ≤ 3 ∧
      ∀ T ∈ S, row m i T ∈ W := by
  suffices ∀ U : Fin 4 → Polynomial K, (∀ a, U a ∈ row m i '' S) → ∀ z : Fin 4 → k,
      (Matrix.of fun a b => (U a).eval (m (C (z b)))).det = 0 by
    obtain ⟨W,hF,hW,ht⟩ := loom_rank (m.comp C) (row m i '' S) this
    exact ⟨W,hF,hW,fun T hT => ht _ ⟨T,hT,rfl⟩⟩
  intro U hu z
  choose T ht he using hu
  let M : Matrix (Fin 4) (Fin 4) (Form k) := Matrix.of fun a b => fixAt i (z b) (T a)
  have hM : M.det = 0 := by
    apply MvPolynomial.funext
    intro w
    obtain ⟨L,f,κ,W,hF,hW,hs⟩ := h w z
    apply κ.injective
    rw [map_zero,map_zero,←RingHom.comp_apply,RingHom.map_det]
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro hi
    let v : Fin 4 → W := fun a => ⟨scan κ w i z (T a),hs _ (ht a)⟩
    have hv : LinearIndependent L v := by
      apply LinearIndependent.of_comp W.subtype
      have heq : W.subtype ∘ v = ((κ.comp (eval w)).mapMatrix M).row := by
        funext a b
        change κ (eval (Function.update w i (z b)) (T a)) = κ (eval w (fixAt i (z b) (T a)))
        rw [fixAt_eval]
      rw [heq]
      exact hi
    have hle := hv.fintype_card_le_finrank.trans hW
    rw [Fintype.card_fin] at hle
    omega
  have hm : m.mapMatrix M = Matrix.of fun a b => (U a).eval (m (C (z b))) := by
    ext a b
    change m (fixAt i (z b) (T a)) = (U a).eval (m (C (z b)))
    rw [fixAt_row,he]
  rw [← hm,← RingHom.map_det,hM,map_zero]

end Loom

/-- The same three-dimensional bound works for all values of the frozen coordinate,
including the first derivatives along each of the remaining parameter directions. -/
theorem loom_space [Infinite k] (h : Quad.Compressed P Q)
    (m : Form k →+* K) (i : Fin 4) (hi : i=2 ∨ i=3) :
    ∃ W : Submodule K (Polynomial K), Module.Finite K W ∧ Module.finrank K W ≤ 3 ∧
      ∀ R ∈ ({P,Q} : Set (Form k)), ∀ v : k, row m i (loom i v R) ∈ W ∧
        ∀ j : Fin 4, j ≠ i → row m i (pderiv j (loom i v R)) ∈ W := by
  let S : Set (Form k) := {T | ∃ R ∈ ({P,Q} : Set (Form k)), ∃ v : k,
      T = loom i v R ∨ ∃ j : Fin 4, j ≠ i ∧ T = pderiv j (loom i v R)}
  have hh : ∀ w z : Fin 4 → k, ∃ (L : Type) (_ : Field L) (κ : k →+* L)
      (W : Submodule L (Fin 4 → L)), Module.Finite L W ∧ Module.finrank L W ≤ 3 ∧
        ∀ T ∈ S, scan κ w i z T ∈ W := by
    intro w z
    obtain ⟨L,f,κ,A,B,_,_,_,hP,hQ⟩ := h (w 0)
    refine ⟨L,f,κ,plane κ z A B,plane_finite ..,plane_rank ..,?_⟩
    rintro T ⟨R,hR,v,ht⟩
    have hr : PencilRows κ (w 0) A B R := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact hP
      exact hQ
    have hv := scan_rows κ w i hi z hr v
    rcases ht with rfl | ⟨j,hj,rfl⟩
    · exact hv.1
    exact hv.2 j hj
  obtain ⟨W,hF,hW,hs⟩ := Loom.scan_rank m i S hh
  refine ⟨W,hF,hW,fun R hR v => ⟨hs _ ⟨R,hR,v,Or.inl rfl⟩,fun j hj => ?_⟩⟩
  exact hs _ ⟨R,hR,v,Or.inr ⟨j,hj,rfl⟩⟩

private theorem loom_map (σ : k →+* k) (i : Fin 4) (v : k) (T : Form k) :
    loom i (σ v) (map σ T) = map σ (loom i v T) := by
  suffices (loom i (σ v)).comp (map σ) = (map σ).comp (loom i v) from
    DFunLike.congr_fun this T
  apply MvPolynomial.ringHom_ext
  · intro c; simp [loom]
  intro j
  fin_cases j <;> simp [loom]

theorem loom_space_map [Infinite k] (h : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433 = z)
    (m : Form k →+* K) (i : Fin 4) (hi : i=2 ∨ i=3) :
    ∃ W : Submodule K (Polynomial K), Module.Finite K W ∧ Module.finrank K W ≤ 3 ∧
      ∀ R ∈ ({map σ P,map σ Q} : Set (Form k)), ∀ v : k, row m i (loom i v R) ∈ W ∧
        ∀ j : Fin 4, j ≠ i → row m i (pderiv j (loom i v R)) ∈ W := by
  have hr : row (m.comp (map σ)) i = (row m i).comp (map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [row]
    intro j; simp [row]
  obtain ⟨W,hF,hW,hs⟩ := loom_space h (m.comp (map σ)) i hi
  refine ⟨W,hF,hW,fun R hR v => ?_⟩
  obtain ⟨T,hT,rfl⟩ : ∃ T ∈ ({P,Q} : Set (Form k)), R = map σ T := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hR
    rcases hR with rfl|rfl
    · exact ⟨P,by simp,rfl⟩
    exact ⟨Q,by simp,rfl⟩
  obtain ⟨u,rfl⟩ : ∃ u : k, v = σ u :=
    ⟨v ^ 2130706433,by rw [map_pow,hσ]⟩
  rw [loom_map]
  simp only [pderiv_map]
  rw [hr] at hs
  exact hs T hT u

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Fiber
set_option linter.all false
open Finset Polynomial
open MvPolynomial (degreeOf monomial_le_degreeOf)
open scoped Classical
variable {k : Type} [Field k]
local notation "B₂" => MvPolynomial (Fin 2) k
local notation "meval" => MvPolynomial.eval
set_option maxHeartbeats 1000000
/-- Simultaneously clear the two denominators of a bidegree-(1,1) polynomial. -/
def lift (F : B₂) (U V R W : Polynomial k) : Polynomial k :=
  ∑ d ∈ F.support, C (F.coeff d) *
    ((if d 0 = 0 then U else V) * (if d 1 = 0 then R else W))

theorem lift_degree {U V R W : Polynomial k} {n m : ℕ} (F : B₂)
    (hu : U.natDegree ≤ n) (hv : V.natDegree ≤ n)
    (hr : R.natDegree ≤ m) (hw : W.natDegree ≤ m) :
    (lift F U V R W).natDegree ≤ n + m := by
  refine natDegree_sum_le_of_forall_le _ _ fun d _ =>
    (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_))
  · split <;> assumption
  split <;> assumption

theorem lift_eval {U V R W : Polynomial k} (F : B₂)
    (hF : ∀ i, degreeOf i F ≤ 1) (x : k) (hu : U.eval x ≠ 0) (hr : R.eval x ≠ 0) :
    (lift F U V R W).eval x = U.eval x * R.eval x *
      meval ![V.eval x / U.eval x, W.eval x / R.eval x] F := by
  conv_rhs => rw [F.as_sum,map_sum,Finset.mul_sum]
  unfold lift
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h₀ := (monomial_le_degreeOf 0 hd).trans (hF _)
  have h₁ := (monomial_le_degreeOf 1 hd).trans (hF _)
  rw [MvPolynomial.eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
  rcases (show d 0=0 ∨ d 0=1 by omega) with e|e <;>
    rcases (show d 1=0 ∨ d 1=1 by omega) with f|f <;>
      simp [e,f] <;> field_simp <;> ring

/-- A single nonzero sample suffices to exclude the identically zero pullback.
No independence or nonvanishing of the two numerators is required. -/
theorem bound {Γ Λ : Finset k} {S T φ : k → k} {U V R W : Polynomial k}
    {n m : ℕ} (F : B₂) (hF : ∀ i, degreeOf i F ≤ 1)
    (hφ : Function.Injective φ)
    (hu : U.natDegree ≤ n) (hv : V.natDegree ≤ n)
    (hr : R.natDegree ≤ m) (hw : W.natDegree ≤ m)
    (hU : ∀ z∈Γ, U.eval (φ z) ≠ 0) (hR : ∀ z∈Γ, R.eval (φ z) ≠ 0)
    (hS : ∀ z∈Γ, S z = V.eval (φ z) / U.eval (φ z))
    (hT : ∀ z∈Γ, T z = W.eval (φ z) / R.eval (φ z))
    (hex : ∃ z ∈ Γ, meval ![S z,T z] F ≠ 0)
    (hΛ : Λ ⊆ Γ) (hz : ∀ z ∈ Λ, meval ![S z,T z] F = 0) :
    Λ.card ≤ n+m := by
  have he (z : k) (h : z∈Γ) : (lift F U V R W).eval (φ z) =
      U.eval (φ z) * R.eval (φ z) * meval ![S z,T z] F := by
    rw [lift_eval F hF _ (hU z h) (hR z h),hS z h,hT z h]
  obtain ⟨a,ha,hne⟩ := hex
  have hn : lift F U V R W ≠ 0 := by
    intro e
    have h := he a ha
    rw [e,eval_zero] at h
    exact mul_ne_zero (mul_ne_zero (hU _ ha) (hR _ ha)) hne h.symm
  rw [← card_image_of_injective Λ hφ]
  refine (card_le_degree_of_subset_roots (p:=lift F U V R W) ?_).trans (lift_degree _ hu hv hr hw)
  intro t ht
  obtain ⟨z,hz',rfl⟩ := mem_image.mp ht
  rw [mem_roots hn,IsRoot.def,he z (hΛ hz'),hz z hz',mul_zero]


end Aster71.Plane.Cubic.Grid.Fiber
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option linter.all false
open Polynomial
open MvPolynomial (pderiv)
variable {k K : Type} [Field k] [Field K]
def RowStable (m : Form k →+* K) (i : Fin 4) (A B : Form k) : Prop :=
  ∀ j, j ≠ i →
    row m i (pderiv j A) ∈ Submodule.span K {row m i A,row m i B} ∧
    row m i (pderiv j B) ∈ Submodule.span K {row m i A,row m i B}

def BasisPair (U V : k[X]) : Prop :=
  U ≠ 0 ∧ U.natDegree ≤ 359 ∧ V.natDegree ≤ 359 ∧
  (V = 0 ∨ ∃ c d : k, U.eval c = 1 ∧ V.eval c = 0 ∧ U.eval d = 0 ∧ V.eval d = 1)

def BilinearAt (ξ : k) (U V R S : k[X]) (F H : Form k) : Prop :=
  ∀ (z w : k) («Y» : k[X]), U.eval z ≠ 0 → R.eval w ≠ 0 →
    («X»-C ξ)^132400 ∣ First.sample z w «Y» F - C (U.eval z * R.eval w) *
      First.sample (V.eval z / U.eval z) (S.eval w / R.eval w) «Y» H

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid
set_option linter.all false
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow (BasisPair)
open scoped Classical
variable {k : Type} [Field k] {Γ : Finset k} {S T v : k → k} {D N : Four k}
    {U V R W : Polynomial k} {σ : k →+* k}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
namespace Fiber

/-- Eliminate a redundant label using a section through a nonzero sample.
The auxiliary denominator may vanish on the section. Only its polynomial
nonvanishing matters, because cancellation precedes evaluation. -/
private theorem cut {A B d n : Bi k} {i : Fin 2} (ha : degreeOf i A = 0)
    (hb : degreeOf i B = 0) (hne : B ≠ 0) (h : A*d=B*n) (x c : k) :
    d * Top.Axis.slice i x (n + C c * d) =
    (n + C c * d) * Top.Axis.slice i x d := by
  have hh := congrArg (Top.Axis.slice i x) h
  rw [map_mul,map_mul,Top.Axis.slice_fixed ha,Top.Axis.slice_fixed hb] at hh
  have hc : Top.Axis.slice i x (C c : Bi k) = C c := by simp [Top.Axis.slice]
  apply mul_left_cancel₀ hne
  rw [map_add,map_mul,hc]
  linear_combination (Top.Axis.slice i x d) * h - d * hh


private theorem test_zero (hs : ∀ z∈Γ,eval ![S z,T z] (pick D 0 0) ≠ 0)
    (hv : ∀ z∈Γ, eval ![S z,T z] (pick N 1 0) + v z * eval ![S z,T z] (pick D 0 0) = 0)
    (c : k) {z : k} (hz : z∈Γ) :
    eval ![S z,T z] (pick N 1 0 + C c * pick D 0 0) = 0 ↔ v z = c := by
  rw [map_add,map_mul,eval_C,eq_neg_of_add_eq_zero_left (hv _ hz),neg_add_eq_zero]
  constructor
  · exact mul_right_cancel₀ (hs _ hz)
  intro h; rw [h]

private theorem eval_cut (F : Bi k) (i : Fin 2) (x : k) (w : Fin 2 → k) :
    eval w (Top.Axis.slice i x F) = eval (Function.update w i x) F := by
  suffices (eval w).comp (Top.Axis.slice i x) = eval (Function.update w i x) from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c; simp [Top.Axis.slice]
  intro j
  by_cases h : j=i
  · subst j; simp [Top.Axis.slice]
  simp [Top.Axis.slice,h]

end Fiber



end Aster71.Plane.Cubic.Grid
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option linter.all false
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
private theorem constant_cancel {M T : K[X]} {c : K} (hc : c≠0)
    (h : M∣C c*T) : M∣T := by
  obtain ⟨U,hU⟩ := h
  refine ⟨C c⁻¹*U,?_⟩
  calc
    T = C c⁻¹*(C c*T) := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
    _ = M*(C c⁻¹*U) := by rw [hU];ring

/-- A repeated root of the cubic discriminant has constant denominator
when both factors of the leading coefficient have degree at most one. -/
theorem repeated_cubic_denominator
    {E T A B C₂ C₁ C₀ L M : K[X]}
    (he : E≠0) (ht : T≠0) (hm : M≠0) (hc : IsCoprime M L)
    (he₁ : E.natDegree≤1) (ht₁ : T.natDegree≤1)
    (h : let d := C (-4:K)*E*T
         let a := A^2-C (4:K)*E*C₂
         let b := C (2:K)*A*B-C (4:K)*E*C₁
         d*L^3+a*L^2*M+b*L*M^2+C₀*M^3=0 ∧
         C (3:K)*d*L^2+C (2:K)*a*L*M+b*M^2=0) : M.natDegree=0 := by
  let d := C (-4:K)*E*T
  let a := A^2-C (4:K)*E*C₂
  let b := C (2:K)*A*B-C (4:K)*E*C₁
  obtain ⟨hg,hg'⟩ := h
  change d*L^3+a*L^2*M+b*L*M^2+C₀*M^3=0 at hg
  change C (3:K)*d*L^2+C (2:K)*a*L*M+b*M^2=0 at hg'
  have h3 : (3:K)≠0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 3).mp Dp)
  have h4 : (-4:K)≠0 := by
    rw [neg_ne_zero]
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp)
  have hd : d≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h4) he) ht
  have hD : d.natDegree≤2 :=
    ((natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans
      (by omega)))
  have hcore : a*L^2+C (2:K)*b*L*M+C (3:K)*C₀*M^2=0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero]
    have hcc : (3:K[X])=C (3:K) := (map_natCast C 3).symm
    have hcc' : (2:K[X])=C (2:K) := (map_natCast C 2).symm
    rw [←hcc,←hcc'] at hg' ⊢
    linear_combination (3:K[X])*hg-L*hg'
  have hMa : M∣a := by
    apply (hc.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-(C (2:K)*b*L+C (3:K)*C₀*M),?_⟩
    linear_combination hcore
  obtain ⟨s,hs⟩ := hMa
  have hM₂ : M^2∣d := by
    apply constant_cancel h3
    apply (hc.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-(C (2:K)*s*L+b),?_⟩
    change C (3:K)*d*L^2+C (2:K)*a*L*M+b*M^2=0 at hg'
    rw [hs] at hg'
    linear_combination hg'
  have hmn := natDegree_le_of_dvd hM₂ hd
  rw [natDegree_pow] at hmn
  by_contra! hz
  have hMdeg : M.natDegree=1 := by omega
  have hI : Irreducible M := irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hm,hMdeg]; rfl)
  have hME : M∣E := by
    rcases hI.isCoprime_or_dvd E with hC|hE
    · have hnew := constant_cancel h4 (show M^2∣C (-4:K)*(E*T) by simpa only [d,mul_assoc] using hM₂)
      rw [mul_comm] at hnew
      have hMT := (hC.pow_left (m:=2)).dvd_of_dvd_mul_right hnew
      have ht₂ := natDegree_le_of_dvd hMT ht
      rw [natDegree_pow,hMdeg] at ht₂
      omega
    · exact hE
  have hMA : M∣A := by
    apply hI.prime.dvd_of_dvd_pow (n:=2)
    have hD := dvd_add (show M∣a from ⟨s,hs⟩) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hME (C (4:K))) C₂)
    simpa only [a,sub_add_cancel] using hD
  have hMb : M∣b := dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hMA (C (2:K))) B)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hME (C (4:K))) C₁)
  obtain ⟨v,hv⟩ := hMb
  have hM₂a : M^2∣a := by
    apply (hc.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-(C (2:K)*v*L+C (3:K)*C₀),?_⟩
    rw [hv] at hcore
    linear_combination hcore
  obtain ⟨t,hz₁⟩ := hM₂a
  have hM₃ : M^3∣d := by
    apply constant_cancel h3
    apply (hc.pow (m:=3) (n:=2)).dvd_of_dvd_mul_right
    refine ⟨-(C (2:K)*t*L+v),?_⟩
    rw [hz₁,hv] at hg'
    linear_combination hg'
  have hlarge := natDegree_le_of_dvd hM₃ hd
  rw [natDegree_pow,hMdeg] at hlarge
  omega

end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
/-- The repeated root is an ordinary velocity polynomial. -/
theorem repeated_cubic_polynomial {E T A B C₂ C₁ C₀ : K[X]}
    (he : E≠0) (ht : T≠0) (he₁ : E.natDegree≤1) (ht₁ : T.natDegree≤1)
    (ℓ : RatFunc K)
    (h : let ψ := algebraMap K[X] (RatFunc K)
         let d := C (-4:K)*E*T
         let a := A^2-C (4:K)*E*C₂
         let b := C (2:K)*A*B-C (4:K)*E*C₁
         let Δ := cubicDisc (ψ d) (ψ a) (ψ b) (ψ C₀)
         Δ.eval ℓ=0 ∧ Δ.derivative.eval ℓ=0) :
    ∃ R : K[X], algebraMap K[X] (RatFunc K) R=ℓ := by
  let ψ := algebraMap K[X] (RatFunc K)
  let d := C (-4:K)*E*T
  let a := A^2-C (4:K)*E*C₂
  let b := C (2:K)*A*B-C (4:K)*E*C₁
  let L := ℓ.num
  let M := ℓ.denom
  have hm : M≠0 := ℓ.denom_ne_zero
  have hψ : ψ L = ℓ*ψ M := (div_eq_iff (RatFunc.algebraMap_ne_zero hm)).mp ℓ.num_div_denom
  have hC (n : ℕ) : ψ (C (n:K))=(n:RatFunc K) := map_natCast (ψ.comp C) n
  obtain ⟨h₁,h₂⟩ := h
  change (cubicDisc (ψ d) (ψ a) (ψ b) (ψ C₀)).eval ℓ=0 at h₁
  change (cubicDisc (ψ d) (ψ a) (ψ b) (ψ C₀)).derivative.eval ℓ=0 at h₂
  simp only [cubicDisc,eval_add,eval_mul,eval_pow,eval_C,eval_X,derivative_add,derivative_mul,
    derivative_pow,derivative_X,derivative_C,eval_zero,eval_one,eval_natCast,eval_ofNat,
    zero_mul,mul_one,one_mul,zero_add,add_zero] at h₁ h₂
  have hg : d*L^3+a*L^2*M+b*L*M^2+C₀*M^3=0 := by
    apply RatFunc.algebraMap_injective K
    change ψ _=ψ _
    simp only [map_add,map_mul,map_pow,map_zero,hψ]
    linear_combination (ψ M)^3*h₁
  have hC₂ : ψ (C (2:K))=(2:RatFunc K) := hC 2
  have hC₃ : ψ (C (3:K))=(3:RatFunc K) := hC 3
  have hg' : C (3:K)*d*L^2+C (2:K)*a*L*M+b*M^2=0 := by
    apply RatFunc.algebraMap_injective K
    change ψ _=ψ _
    simp only [map_add,map_mul,map_pow,map_zero,hψ,hC₂,hC₃]
    linear_combination (ψ M)^2*h₂
  have hM : M.natDegree=0 :=
    repeated_cubic_denominator he ht hm ℓ.isCoprime_num_denom.symm he₁ ht₁ ⟨hg,hg'⟩
  have hM₁ : M=1 := by
    have hm₀ := eq_C_of_natDegree_eq_zero hM
    rw [←hM,coeff_natDegree,(show M.Monic from ℓ.monic_denom).leadingCoeff,map_one] at hm₀
    exact hm₀
  exact ⟨L,by rw [hψ,hM₁,map_one,mul_one]⟩

/-- Completing the square and extracting the repeated factor leaves a
polynomial square root, with the same normalization in both descriptions. -/
theorem factor_cubic_value {d a b c R V H : K[X]}
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hV : V-R≠0) (hH : H^2=d*V^3+a*V^2+b*V+c) :
    ∃ «Z» : K[X], H=(V-R)*«Z» ∧ «Z»^2=d*V+a+2*d*R := by
  have hF : H^2=(V-R)^2*(d*V+a+2*d*R) := by
    rw [hH]
    linear_combination hr+(V-R)*hr'
  have hdiv : (V-R)∣H := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp ⟨_,hF⟩
  obtain ⟨«Z»,hZ⟩ := hdiv
  refine ⟨«Z»,hZ,?_⟩
  rw [hZ,mul_pow] at hF
  exact mul_left_cancel₀ (pow_ne_zero _ hV) hF

/-- The homogeneous calculation also works over a polynomial coefficient
ring, ensuring that label specialization introduces no new denominator. -/
theorem factor_cubic_homogeneous {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    {d a b c R P Q «Y» : A}
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hP : P-Q*R≠0) (hy : «Y»^2=d*(P^3*Q)+a*(P^2*Q^2)+b*(P*Q^3)+c*Q^4) :
    ∃ «Z», «Y»=(P-Q*R)*«Z» ∧ «Z»^2=d*P*Q+(a+2*d*R)*Q^2 := by
  have hF : «Y»^2=(P-Q*R)^2*(d*P*Q+(a+2*d*R)*Q^2) := by
    linear_combination hy+Q^3*(P-Q*R)*hr'+Q^4*hr
  have hdiv : (P-Q*R)∣«Y» := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp ⟨_,hF⟩
  obtain ⟨«Z»,hZ⟩ := hdiv
  refine ⟨«Z»,hZ,?_⟩
  rw [hZ,mul_pow] at hF
  exact mul_left_cancel₀ (pow_ne_zero _ hP) hF

theorem repeated_root_unique {Δ : K[X]} (hn : Δ≠0) (hdeg : Δ.natDegree≤3)
    {x y : K} (hx : Δ.eval x=0) (hx' : Δ.derivative.eval x=0)
    (hy : Δ.eval y=0) (hy' : Δ.derivative.eval y=0) : x=y := by
  by_contra h
  have hxp : («X»-C x)^2∣Δ := (le_rootMultiplicity_iff hn).mp
    ((one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hx,hx'⟩)
  have hyp : («X»-C y)^2∣Δ := (le_rootMultiplicity_iff hn).mp
    ((one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hy,hy'⟩)
  have hcop : IsCoprime («X»-C x) («X»-C y) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hprod := (hcop.pow (m:=2) (n:=2)).mul_dvd hxp hyp
  have hmax := natDegree_le_of_dvd hprod hn
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) (pow_ne_zero _ (X_sub_C_ne_zero y)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at hmax
  omega

end
end Aster71.Plane.QuadTaylor.Singular
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option linter.all false
open Polynomial
open MvPolynomial (degreeOf eval₂Hom)
variable {k K : Type} [Field k] [Field K]
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
/-- The outer variable is the velocity and the coefficient polynomial
uses the label. -/
def doubleCurve (ι : k →+* K) (ξ y : K) : Form k →+* Polynomial (Polynomial K) :=
  eval₂Hom (C.comp (C.comp ι)) ![C (C ξ),C (C y),«X»,C «X»]

theorem doubleCurve_label (ι : k →+* K) (ξ y s : K) (P : Form k) :
    (doubleCurve ι ξ y P).map (evalRingHom s) = Vertical.curve ι ξ y 0 s P := by
  suffices (mapRingHom (evalRingHom s)).comp (doubleCurve ι ξ y) = Vertical.curve ι ξ y 0 s from
    DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [doubleCurve,Vertical.curve]
  intro i
  fin_cases i <;> simp [doubleCurve,Vertical.curve]

theorem doubleCurve_width (ι : k →+* K) (ξ y : K) (P : Form k) :
    (doubleCurve ι ξ y P).natDegree ≤ degreeOf 2 P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  unfold doubleCurve
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [RingHom.comp_apply,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty,mul_one,←map_pow]
  refine (natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans
    ((natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)))
  simpa [natDegree_pow] using MvPolynomial.le_degreeOf_of_mem_support 2 hm

theorem doubleCurve_constant (ι : k →+* K) (ξ y s : K) (P : Form k)
    (hs : degreeOf 3 P=0) :
    doubleCurve ι ξ y P = (Vertical.curve ι ξ y 0 s P).map C := by
  let L := doubleCurve ι ξ y
  let R := (mapRingHom C).comp (Vertical.curve ι ξ y 0 s)
  change L P=R P
  refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
  · ext r
    simp [L,R,doubleCurve,Vertical.curve]
  · fin_cases i
    · simp [L,R,doubleCurve,Vertical.curve]
    · simp [L,R,doubleCurve,Vertical.curve]
    · simp [L,R,doubleCurve,Vertical.curve]
    · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi hs).elim

def strandOfRows (K : Type) [Field K] : Polynomial (Polynomial K) →+* Polynomial (RatFunc K) :=
  eval₂RingHom (mapRingHom RatFunc.C) (C RatFunc.X)

theorem strandOfRows_curve (ι : k →+* K) (ξ y : K) (P : Form k) :
    strandOfRows K (doubleCurve ι ξ y P)=Vertical.strand ι ξ y 0 P := by
  suffices (strandOfRows K).comp (doubleCurve ι ξ y)=Vertical.strand ι ξ y 0 from
    DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [strandOfRows,doubleCurve,Vertical.strand,Label.strand]
  intro i
  fin_cases i <;> simp [strandOfRows,doubleCurve,Vertical.strand,Label.strand]

theorem strandOfRows_constants (F : K[X]) :
    strandOfRows K (F.map C)=C (algebraMap K[X] (RatFunc K) F) := by
  suffices (strandOfRows K).comp (mapRingHom C)=C.comp (algebraMap K[X] (RatFunc K)) from
    DFunLike.congr_fun this F
  apply Polynomial.ringHom_ext
  · intro r
    simp [strandOfRows,RatFunc.algebraMap_C]
  · simp [strandOfRows,RatFunc.algebraMap_X]


end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option linter.all false
open Polynomial
variable {A : Type} [CommRing A] [IsDomain A]
set_option maxHeartbeats 1450000
set_option maxRecDepth 13000
private theorem degree_lower_term {F G : A[X]} (h : F+G=0)
    (hG : G.natDegree<F.natDegree) : False := by
  have he := natDegree_add_eq_left_of_natDegree_lt hG
  rw [h,natDegree_zero] at he
  omega

theorem cubic_root_width {U a b c : A[X]} {n : ℕ}
    (ha : a.natDegree≤n) (hb : b.natDegree≤2*n) (hc : c.natDegree≤3*n)
    (h : U^3+a*U^2+b*U+c=0) : U.natDegree≤n := by
  by_contra! hh
  have h₁ : (a*U^2).natDegree<3*U.natDegree := (natDegree_mul_le ..).trans_lt (by rw [natDegree_pow];omega)
  have h₂ : (b*U).natDegree<3*U.natDegree := (natDegree_mul_le ..).trans_lt (by omega)
  have h₃ : c.natDegree<3*U.natDegree := by omega
  have ht : (a*U^2+b*U+c).natDegree < (U^3).natDegree := by
    rw [natDegree_pow]
    exact (natDegree_add_le ..).trans_lt (max_lt ((natDegree_add_le ..).trans_lt (max_lt h₁ h₂)) h₃)
  exact degree_lower_term (by simpa only [add_assoc] using h) ht

theorem cubic_repeated_width {U a b c : A[X]}
    (ha : a.natDegree≤4) (hb : b.natDegree≤7) (hc : c.natDegree≤10)
    (h : U^3+a*U^2+b*U+c=0) (h' : 3*U^2+2*a*U+b=0) : U.natDegree≤3 := by
  have hU := cubic_root_width ha (hb.trans (by decide : 7≤2*4)) (hc.trans (by decide : 10≤3*4)) h
  by_contra! hU'
  have hU₄ : U.natDegree=4 := by omega
  have hl : a.natDegree≤3 := by
    by_contra! hl
    have ha₄ : a.natDegree=4 := by omega
    have han : a≠0 := fun e => by rw [e,natDegree_zero] at ha₄; contradiction
    have hun : U≠0 := fun e => by rw [e,natDegree_zero] at hU₄; contradiction
    have he : a*U^2+((2*b)*U+3*c)=0 := by
      linear_combination (3:A[X])*h-U*h'
    have h₁ : ((2*b)*U).natDegree≤11 := by
      have ha : ((2:A[X])*b).natDegree≤b.natDegree := (natDegree_mul_le ..).trans (by rw [natDegree_ofNat,zero_add])
      exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right ha _).trans (by omega))
    have h₂ : ((3:A[X])*c).natDegree≤10 := (natDegree_mul_le ..).trans (by rw [natDegree_ofNat,zero_add]; exact hc)
    have h₃ : (a*U^2).natDegree=12 := by rw [natDegree_mul han (pow_ne_zero _ hun),natDegree_pow,ha₄,hU₄]
    exact degree_lower_term he ((natDegree_add_le ..).trans_lt (max_lt (h₁.trans_lt (by omega)) (h₂.trans_lt (by omega))))
  have huv : (U^3).natDegree=12 := by rw [natDegree_pow,hU₄]
  have h₁ : (a*U^2).natDegree≤11 := (natDegree_mul_le ..).trans (by rw [natDegree_pow]; omega)
  have h₂ : (b*U).natDegree≤11 := (natDegree_mul_le ..).trans (by omega)
  have h₃ : (a*U^2+b*U+c).natDegree≤11 :=
    (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le h₁ h₂)) (hc.trans Dp))
  rw [add_assoc] at h₃
  exact degree_lower_term (by simpa only [add_assoc] using h) (by omega)

theorem cubic_scaled_repeated {d a b c R : A[X]}
    (h : d*R^3+a*R^2+b*R+c=0) (h' : 3*d*R^2+2*a*R+b=0) :
    (d*R)^3+a*(d*R)^2+(d*b)*(d*R)+d^2*c=0 ∧
    3*(d*R)^2+2*a*(d*R)+d*b=0 := by
  constructor
  · linear_combination d^2*h
  · linear_combination d*h'

theorem cubic_second_root_width {d a b c R : A[X]}
    (hd : d.natDegree≤2) (ha : a.natDegree≤4) (hb : b.natDegree≤6) (hc : c.natDegree≤8)
    (h : d*R^3+a*R^2+b*R+c=0) (h' : 3*d*R^2+2*a*R+b=0) :
    (d*R).natDegree≤4 := by
  obtain ⟨h0,_⟩ := cubic_scaled_repeated h h'
  exact cubic_root_width ha ((natDegree_mul_le ..).trans (by omega))
    ((natDegree_mul_le ..).trans (by rw [natDegree_pow];omega)) h0

theorem cubic_second_root_width_low {d a b c R : A[X]}
    (hd : d.natDegree≤1) (ha : a.natDegree≤4) (hb : b.natDegree≤6) (hc : c.natDegree≤8)
    (h : d*R^3+a*R^2+b*R+c=0) (h' : 3*d*R^2+2*a*R+b=0) :
    (d*R).natDegree≤3 := by
  obtain ⟨h0,h1⟩ := cubic_scaled_repeated h h'
  exact cubic_repeated_width ha ((natDegree_mul_le ..).trans (by omega))
    ((natDegree_mul_le ..).trans (by rw [natDegree_pow];omega)) h0 h1

theorem cubic_root_factor_width {d a R P Q «Z» : A[X]}
    (hd : d.natDegree≤2) (ha : a.natDegree≤4) (hR : (d*R).natDegree≤4)
    (hP : P.natDegree≤2) (hQ : Q.natDegree=0)
    (hZ : «Z»^2=d*P*Q+(a+2*d*R)*Q^2) : «Z».natDegree≤2 := by
  have h₂ : ((2:A[X])*(d*R)).natDegree≤4 := (natDegree_mul_le ..).trans (by rw [natDegree_ofNat,zero_add]; exact hR)
  have h₁ : (d*P*Q).natDegree≤4 := (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_mul_le ..) _).trans (by omega))
  have h₃ : ((a+2*d*R)*Q^2).natDegree≤4 := by
    refine (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_add_le ..) _).trans ?_)
    rw [natDegree_pow,hQ]
    have hm := max_le ha h₂
    simpa only [mul_zero,add_zero,mul_assoc] using hm
  have hz := (natDegree_add_le ..).trans (max_le h₁ h₃)
  rw [←hZ,natDegree_pow] at hz
  omega

end Aster71.Plane.QuadTaylor.Singular
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 550000
set_option maxRecDepth 15000
private theorem cubic_aeval {L M : Type} [Field L] [Field M] [Algebra L M]
    (a b c d : L) (x : M) :
    aeval x (cubicDisc a b c d)=(cubicDisc (algebraMap L M a) (algebraMap L M b)
      (algebraMap L M c) (algebraMap L M d)).eval x := by
  rw [aeval_def,←eval_map]
  simp only [cubicDisc,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]

private theorem extend_value (F : K[X]) :
    extend K F=algebraMap (RatFunc K) (RatFunc (RatFunc K)) (algebraMap K[X] (RatFunc K) F) := rfl

/-- A varying family of polynomial slopes on one velocity chart has a
polynomial double root in its cubic discriminant. -/
theorem cubic_chart_root (ι : k →+* K) (ξ y v s : K) (u w : k)
    (h : FormalFlow P Q H) (hwt : weightedTotalDegree Fin.val H≤7)
    (hzero : part H 2 1=0) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hvar : eval₂Hom ι ![ξ,y,v,s]
      (Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q)≠0)
    (hE : curve ι ξ y 0 s (part H 0 2)≠0) (hT : curve ι ξ y 0 s (part H 3 0)≠0)
    (hq : curve ι ξ y 0 s Q≠0) (hj : curve ι ξ y 0 s (echo H P Q)≠0) :
    let cv := curve ι ξ y 0 s
    let d := cv (discLead H)
    let a := cv (discQuad H)
    let b := cv (discLin H)
    let c := cv (discConst H)
    ∃ R : K[X], d*R^3+a*R^2+b*R+c=0 ∧ 3*d*R^2+2*a*R+b=0 := by
  let L := RatFunc K
  let I : K →+* L := RatFunc.C
  let M := RatFunc L
  let ψ := algebraMap K[X] L
  let κ := algebraMap L[X] M
  let cv := curve ι ξ y 0 s
  let d := cv (discLead H)
  let a := cv (discQuad H)
  let b := cv (discLin H)
  let c := cv (discConst H)
  let ω := κ.comp (strand ι ξ y 0)
  let U := strand ι ξ y 0 P
  let V := strand ι ξ y 0 Q
  let N := κ U / κ V
  let «Y» := ω (echo H P Q)/(ω Q)^2
  letI : CharP L 2130706433 := charP_of_injective_ringHom I.injective _
  have hv := strand_var (P:=P) (Q:=Q) ι ξ y 0 v s u w hvar
  change U.eval (I (ι u))*V.eval (I (ι w))-U.eval (I (ι w))*V.eval (I (ι u))≠0 at hv
  have hUn : U≠0 := fun e => hv (by simp [e])
  have hVn : V≠0 := fun e => hv (by simp [e])
  have hN : ¬ IsAlgebraic L N := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨b,he⟩
    have h₀ := (div_eq_iff (RatFunc.algebraMap_ne_zero hVn)).mp he
    rw [←RatFunc.algebraMap_C,←map_mul] at h₀
    have h₁ := RatFunc.algebraMap_injective _ h₀
    rw [h₁,eval_mul,eval_mul,eval_C,eval_C] at hv
    apply hv
    ring
  have hN₁ : N.num.natDegree<2130706433 :=
    ((natDegree_le_of_dvd (RatFunc.num_div_dvd U hVn) hUn).trans
      ((strand_degree ..).trans hpz)).trans_lt Dp
  have hN₂ : N.denom.natDegree<2130706433 :=
    ((natDegree_le_of_dvd (RatFunc.denom_div_dvd U V) hVn).trans
      ((strand_degree ..).trans hqz)).trans_lt Dp
  have hpart (i j : ℕ) : ω (part H i j)=extend K (cv (part H i j)) :=
    strand_constant ι ξ y 0 s _ (part_free H i j)
  have hd' : ω (discLead H)=extend K d := by
    simp only [discLead,d,map_mul,map_neg,map_ofNat,hpart]
  have ha' : ω (discQuad H)=extend K a := by
    simp only [discQuad,a,map_sub,map_mul,map_pow,map_ofNat,hpart]
  have hb' : ω (discLin H)=extend K b := by
    simp only [discLin,b,map_sub,map_mul,map_ofNat,hpart]
  have hc' : ω (discConst H)=extend K c := by
    simp only [discConst,c,map_sub,map_mul,map_pow,map_ofNat,hpart]
  have hVQ : ω Q≠0 := RatFunc.algebraMap_ne_zero hVn
  have hYa := FormalFlow.cubic_disc_value h hwt hzero hqd hQ ω hVQ
  rw [hd',ha',hb',hc'] at hYa
  change «Y»^2=(cubicDisc (extend K d) (extend K a) (extend K b) (extend K c)).eval N at hYa
  have hY : «Y»^2=aeval N (cubicDisc (ψ d) (ψ a) (ψ b) (ψ c)) := by
    rw [cubic_aeval]
    rw [extend_value,extend_value,extend_value,extend_value] at hYa
    exact hYa
  let n := ψ (cv P)/ψ (cv Q)
  let e := ψ (cv (echo H P Q))/(ψ (cv Q))^2
  have hen : e≠0 := div_ne_zero (RatFunc.algebraMap_ne_zero hj) (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))
  have heval : e^2=(cubicDisc (ψ d) (ψ a) (ψ b) (ψ c)).eval n :=
    FormalFlow.cubic_disc_value h hwt hzero hqd hQ (ψ.comp cv) (RatFunc.algebraMap_ne_zero hq)
  have hdn : d≠0 := by
    have hd₀ : (-4:K[X])≠0 := by
      rw [neg_ne_zero]
      rw [show (4:K[X])=C (4:K) from (map_natCast C 4).symm]
      exact C_ne_zero.mpr (by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp))
    simpa only [discLead,d,map_mul,map_neg,map_ofNat] using mul_ne_zero (mul_ne_zero hd₀ hE) hT
  obtain ⟨ℓ,hℓ,hℓ'⟩ := cubic_ratfunc_at (ψ d) (ψ a) (ψ b) (ψ c) (RatFunc.algebraMap_ne_zero hdn)
    n e hen heval N «Y» hN hN₁ hN₂ hY
  have hE₁ : (cv (part H 0 2)).natDegree≤1 := (curve_width ..).trans (by
    by_cases h : part H 0 2=0
    · simp [h]
    · have hx := part_degree hwt h
      omega)
  have hT₁ : (cv (part H 3 0)).natDegree≤1 := (small_curve (H:=H) ι ξ y 0 s hwt).hr
  have hd₀ : d=C (-4:K)*cv (part H 0 2)*cv (part H 3 0) := by
    simp only [d,discLead,map_mul,map_neg,map_ofNat]
  have ha₀ : a=(cv (part H 1 1))^2-C (4:K)*cv (part H 0 2)*cv (part H 2 0) := by
    simp only [a,discQuad,map_mul,map_sub,map_pow,map_ofNat]
  have hb₀ : b=C (2:K)*cv (part H 1 1)*cv (part H 0 1)-
      C (4:K)*cv (part H 0 2)*cv (part H 1 0) := by
    simp only [b,discLin,map_mul,map_sub,map_ofNat]
  have hβ : ∃ R : K[X], ψ R=ℓ := by
    apply repeated_cubic_polynomial (A:=cv (part H 1 1)) (B:=cv (part H 0 1))
      (C₂:=cv (part H 2 0)) (C₁:=cv (part H 1 0)) (C₀:=c) hE hT hE₁ hT₁ ℓ
    rw [←hd₀,←ha₀,←hb₀]
    exact ⟨hℓ,hℓ'⟩
  obtain ⟨R,hR⟩ := hβ
  rw [←hR] at hℓ hℓ'
  refine ⟨R,RatFunc.algebraMap_injective K ?_,RatFunc.algebraMap_injective K ?_⟩
  · simp only [cubicDisc,eval_add,eval_mul,eval_C,eval_X,eval_pow] at hℓ
    simpa only [d,a,b,c,map_add,map_mul,map_pow,map_zero] using hℓ
  · simp only [cubicDisc,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X,
      eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_natCast,eval_ofNat,eval_zero,eval_one,
      one_mul,mul_one,zero_mul,zero_add,add_zero] at hℓ'
    simp only [map_add,map_mul,map_pow,map_zero,map_ofNat]
    linear_combination hℓ'

end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option linter.all false
open Polynomial
variable {A : Type} [CommRing A] [IsDomain A]
set_option maxHeartbeats 1200000
theorem cubic_sign_at {d a R P Q «Z» U : A[X]} {v : A}
    (hd : d.eval v=0) (ha : a.eval v=(U.eval v)^2)
    (hz : «Z»^2=d*P*Q+(a+2*d*R)*Q^2) :
    «Z».eval v=U.eval v*Q.eval v ∨ «Z».eval v=-(U.eval v*Q.eval v) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have h := congrArg (eval v) hz
  simpa only [eval_pow,eval_add,eval_mul,hd,eval_ofNat,ha,zero_mul,mul_zero,add_zero,
    zero_add,mul_pow] using h

/-- When the quadratic leading coefficient is constant in the velocity,
the quartic term of the discriminant determines the same sign for every label. -/
theorem cubic_sign_top {d a r P Q «Z» U : A[X]}
    (hd : d.natDegree≤1) (hr : r.natDegree≤3) (hp : P.natDegree≤2)
    (hq : Q.natDegree=0) (hz : «Z».natDegree≤2) (hu : U.natDegree≤2)
    (ha : (a-U^2).natDegree≤3)
    (he : «Z»^2=d*P*Q+(a+2*r)*Q^2) :
    «Z».coeff 2=U.coeff 2*Q.coeff 0 ∨ «Z».coeff 2=-(U.coeff 2*Q.coeff 0) := by
  let V := d*P*Q+(a-U^2+2*r)*Q^2
  have hda := (natDegree_mul_le (p:=d) (q:=P)).trans (show d.natDegree+P.natDegree≤3 by omega)
  have h₀ : (d*P*Q).natDegree≤3 := (natDegree_mul_le ..).trans (by omega)
  have h₂ : ((2:A[X])*r).natDegree≤3 := (natDegree_mul_le ..).trans
    (by rw [natDegree_ofNat,zero_add];exact hr)
  have h₁ : (a-U^2+2*r).natDegree≤3 := (natDegree_add_le ..).trans (max_le ha h₂)
  have hq₂ : (Q^2).natDegree=0 := by rw [natDegree_pow,hq]
  have hV : V.natDegree≤3 := (natDegree_add_le ..).trans
    (max_le h₀ ((natDegree_mul_le ..).trans (by omega)))
  have hf : «Z»^2=(U*Q)^2+V := by dsimp only [V]; linear_combination he
  have hUQ : (U*Q).natDegree≤2 := (natDegree_mul_le ..).trans (by omega)
  have h := congrArg (fun q : A[X] => q.coeff 4) hf
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hV.trans_lt Dp),add_zero] at h
  have hZ := coeff_pow_of_natDegree_le (m:=2) hz
  have hW := coeff_pow_of_natDegree_le (m:=2) hUQ
  change («Z»^2).coeff 4=(«Z».coeff 2)^2 at hZ
  change ((U*Q)^2).coeff 4=((U*Q).coeff 2)^2 at hW
  rw [hZ,hW] at h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have hb := coeff_mul_add_eq_of_natDegree_le hu (le_of_eq hq)
  simpa only [Nat.add_zero,hb] using h

end Aster71.Plane.QuadTaylor.Singular
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial FormalFlow Vertical
section
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
theorem doubleCurve_disc (ι : k →+* K) (ξ y s : K) :
    doubleCurve ι ξ y (discLead H)=(curve ι ξ y 0 s (discLead H)).map C ∧
    doubleCurve ι ξ y (discQuad H)=(curve ι ξ y 0 s (discQuad H)).map C ∧
    doubleCurve ι ξ y (discLin H)=(curve ι ξ y 0 s (discLin H)).map C ∧
    doubleCurve ι ξ y (discConst H)=(curve ι ξ y 0 s (discConst H)).map C := by
  have h (i j : ℕ) := doubleCurve_constant ι ξ y s _ (part_free H i j)
  constructor
  · simp only [←coe_mapRingHom,discLead,map_mul,map_neg,map_ofNat,h]
  constructor
  · simp only [←coe_mapRingHom,discQuad,map_sub,map_mul,map_pow,map_ofNat,h]
  constructor
  · simp only [←coe_mapRingHom,discLin,map_sub,map_mul,map_ofNat,h]
  · simp only [←coe_mapRingHom,discConst,map_sub,map_mul,map_pow,map_ofNat,h]

/-- The discriminant factors on the polynomial chart simultaneously for
all labels, including labels at which the repeated factor vanishes. -/
theorem cubic_chart_factor (ι : k →+* K) (ξ y v s : K) (u w : k)
    (h : FormalFlow P Q H) (hwt : weightedTotalDegree Fin.val H≤7)
    (hzero : part H 2 1=0) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hvar : eval₂Hom ι ![ξ,y,v,s]
      (Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q)≠0)
    (hE : curve ι ξ y 0 s (part H 0 2)≠0) (hT : curve ι ξ y 0 s (part H 3 0)≠0)
    (hq : curve ι ξ y 0 s Q≠0) (hj : curve ι ξ y 0 s (echo H P Q)≠0) :
    let cv := curve ι ξ y 0 s
    let d := cv (discLead H)
    let a := cv (discQuad H)
    let b := cv (discLin H)
    let c := cv (discConst H)
    let L := doubleCurve ι ξ y
    ∃ (R : K[X]) («Z» : (K[X])[X]),
      d*R^3+a*R^2+b*R+c=0 ∧ 3*d*R^2+2*a*R+b=0 ∧
      L (echo H P Q)=(L P-L Q*R.map C)*«Z» ∧
      «Z»^2=d.map C*L P*L Q+(a+2*d*R).map C*(L Q)^2 := by
  let cv := curve ι ξ y 0 s
  let d := cv (discLead H)
  let a := cv (discQuad H)
  let b := cv (discLin H)
  let c := cv (discConst H)
  let L := doubleCurve ι ξ y
  let φ := mapRingHom (C : K →+* K[X])
  obtain ⟨R,hr,hr'⟩ := cubic_chart_root ι ξ y v s u w h hwt hzero hqd hQ hpz hqz hvar hE hT hq hj
  have hR : L P-L Q*φ R≠0 := by
    intro ht
    have hw' := congrArg (strandOfRows K) (sub_eq_zero.mp ht)
    simp only [map_mul,strandOfRows_curve] at hw'
    change strandOfRows K (doubleCurve ι ξ y P)=strandOfRows K (L Q)*
      strandOfRows K (R.map C) at hw'
    rw [strandOfRows_curve,strandOfRows_curve,strandOfRows_constants] at hw'
    have hvar' := strand_var (P:=P) (Q:=Q) ι ξ y 0 v s u w hvar
    apply hvar'
    rw [hw',eval_mul,eval_mul,eval_C,eval_C]
    ring
  obtain ⟨hd,ha,hb,hc⟩ := doubleCurve_disc (H:=H) ι ξ y s
  have he := congrArg L (FormalFlow.cleared_cubic_disc h hwt hzero hqd hQ)
  simp only [L,map_mul,map_add,map_pow,hd,ha,hb,hc] at he
  have hm : φ d*(φ R)^3+φ a*(φ R)^2+φ b*φ R+φ c=0 := by
    simpa only [map_mul,map_pow,map_add,map_zero] using congrArg φ hr
  have hm' : 3*φ d*(φ R)^2+2*φ a*φ R+φ b=0 := by
    simpa only [map_mul,map_pow,map_add,map_zero,map_ofNat] using congrArg φ hr'
  obtain ⟨«Z»,hz,hz'⟩ := factor_cubic_homogeneous hm hm' hR he
  refine ⟨R,«Z»,hr,hr',hz,?_⟩
  change _=φ d*L P*L Q+φ (a+2*d*R)*(L Q)^2
  simpa only [map_add,map_mul,map_ofNat] using hz'

end
section
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1450000
set_option maxRecDepth 13000
theorem curve_conjugate (ι : k →+* K) (ξ y s : K) (σ : k →+* k) (τ : K →+* K)
    (hτ : ∀ a, τ (ι a)=ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y) (P : Form k) :
    (curve ι ξ y 0 s P).map τ=curve ι ξ y 0 (τ s) (MvPolynomial.map σ P) := by
  suffices (mapRingHom τ).comp (curve ι ξ y 0 s) =
      (curve ι ξ y 0 (τ s)).comp (MvPolynomial.map σ) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [curve,hτ]
  intro i
  fin_cases i <;> simp [curve,hξ,hy]

theorem echo_conjugate (σ : k →+* k) (δ : k)
    (hδ : ∀ i j, MvPolynomial.map σ (part H i j)=MvPolynomial.C δ*part H i j) :
    MvPolynomial.map σ (echo H P Q)=MvPolynomial.C δ *
      echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q) := by
  simp only [echo,pulse,Rank.side,map_add,map_sub,map_mul,map_pow,map_ofNat,MvPolynomial.map_X,
    ←MvPolynomial.pderiv_map,hδ]
  ring

theorem disc_conjugate (σ : k →+* k) (δ : k)
    (hδ : ∀ i j, MvPolynomial.map σ (part H i j)=MvPolynomial.C δ*part H i j) :
    MvPolynomial.map σ (discLead H)=(MvPolynomial.C δ)^2*discLead H ∧
    MvPolynomial.map σ (discQuad H)=(MvPolynomial.C δ)^2*discQuad H ∧
    MvPolynomial.map σ (discLin H)=(MvPolynomial.C δ)^2*discLin H ∧
    MvPolynomial.map σ (discConst H)=(MvPolynomial.C δ)^2*discConst H := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [discLead,discQuad,discLin,discConst,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,hδ] <;> ring

theorem curve_disc_conjugate (ι : k →+* K) (ξ y s : K) (σ : k →+* k) (τ : K →+* K) (δ : k)
    (hτ : ∀ a, τ (ι a)=ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (hδ : ∀ i j, MvPolynomial.map σ (part H i j)=MvPolynomial.C δ*part H i j) :
    let cv := curve ι ξ y 0 s
    (cv (discLead H)).map τ=C (ι δ)^2*cv (discLead H) ∧
    (cv (discQuad H)).map τ=C (ι δ)^2*cv (discQuad H) ∧
    (cv (discLin H)).map τ=C (ι δ)^2*cv (discLin H) ∧
    (cv (discConst H)).map τ=C (ι δ)^2*cv (discConst H) := by
  let cv := curve ι ξ y 0 s
  have hc (i j : ℕ) : (curve ι ξ y 0 (τ s)) (part H i j)=cv (part H i j) :=
    curve_part ι ξ y 0 (τ s) s H i j
  have ht (F : Form k) := curve_conjugate ι ξ y s σ τ hτ hξ hy F
  obtain ⟨hd,ha,hb,hc'⟩ := disc_conjugate σ δ hδ
  have hd' : (curve ι ξ y 0 (τ s)) (discLead H)=cv (discLead H) := by
    simp only [cv,discLead,map_neg,map_mul,map_ofNat,hc]
  have ha' : (curve ι ξ y 0 (τ s)) (discQuad H)=cv (discQuad H) := by
    simp only [cv,discQuad,map_sub,map_mul,map_pow,map_ofNat,hc]
  have hb' : (curve ι ξ y 0 (τ s)) (discLin H)=cv (discLin H) := by
    simp only [cv,discLin,map_sub,map_mul,map_ofNat,hc]
  have he' : (curve ι ξ y 0 (τ s)) (discConst H)=cv (discConst H) := by
    simp only [cv,discConst,map_sub,map_mul,map_pow,map_ofNat,hc]
  have hC : (curve ι ξ y 0 (τ s)) (MvPolynomial.C δ)=C (ι δ) := by simp [curve]
  refine ⟨?_,?_,?_,?_⟩
  · rw [ht,hd,map_mul,map_pow,hC,hd']
  · rw [ht,ha,map_mul,map_pow,hC,ha']
  · rw [ht,hb,map_mul,map_pow,hC,hb']
  · rw [ht,hc',map_mul,map_pow,hC,he']

theorem curve_piece_conjugate (ι : k →+* K) (ξ y s : K) (σ : k →+* k) (τ : K →+* K) (δ : k)
    (hτ : ∀ a, τ (ι a)=ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (hδ : ∀ i j, MvPolynomial.map σ (part H i j)=MvPolynomial.C δ*part H i j) (i j : ℕ) :
    (curve ι ξ y 0 s (part H i j)).map τ=C (ι δ)*curve ι ξ y 0 s (part H i j) := by
  rw [curve_conjugate ι ξ y s σ τ hτ hξ hy,hδ,map_mul,curve_part ι ξ y 0 (τ s) s]
  simp [curve]

end
end
section
open Polynomial
variable {K : Type} [Field K]
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
def onLabel (s : K) : (K[X])[X] →+* K[X] :=
  mapRingHom (evalRingHom s)

theorem onLabel_constant (s : K) (A : K[X]) : onLabel s (A.map C)=A := by
  ext n
  simp [onLabel,coeff_map]

def layerQuotient (s q : K) («Z» : (K[X])[X]) : K[X] := C q⁻¹*onLabel s «Z»

theorem layerQuotient_num {s q : K} (hq : q≠0) («Z» : (K[X])[X]) :
    C q*layerQuotient s q «Z»=onLabel s «Z» := by
  rw [layerQuotient,←mul_assoc,←map_mul,mul_inv_cancel₀ hq,map_one,one_mul]

theorem layerQuotient_width (s q : K) («Z» : (K[X])[X]) :
    (layerQuotient s q «Z»).natDegree≤«Z».natDegree :=
  (natDegree_C_mul_le ..).trans natDegree_map_le

theorem cubic_factor_specialize {d a R : K[X]} {P Q «Y» «Z» : (K[X])[X]} {s q : K}
    (hq : q≠0) (hC : onLabel s Q=C q)
    (hY : «Y»=(P-Q*R.map C)*«Z») (hZ : «Z»^2=d.map C*P*Q+(a+2*d*R).map C*Q^2) :
    let N := layerQuotient s q P
    let U := layerQuotient s q «Z»
    let V := C (q^2)⁻¹*onLabel s «Y»
    V=(N-R)*U ∧ U^2=d*N+a+2*d*R := by
  let N := layerQuotient s q P
  let U := layerQuotient s q «Z»
  let V := C (q^2)⁻¹*onLabel s «Y»
  have hN := layerQuotient_num (s:=s) hq P
  have hU := layerQuotient_num (s:=s) hq «Z»
  have hq₀ : C q^2≠0 := pow_ne_zero 2 (C_ne_zero.mpr hq)
  have hV : C q^2*V=onLabel s «Y» := by
    dsimp only [V]
    rw [←map_pow,←mul_assoc,←map_mul,mul_inv_cancel₀ (pow_ne_zero _ hq),map_one,one_mul]
  have hY' := congrArg (onLabel s) hY
  have hZ' := congrArg (onLabel s) hZ
  simp only [map_mul,map_sub,map_add,map_pow,onLabel_constant,hC,←hN,←hU] at hY' hZ'
  refine ⟨mul_left_cancel₀ hq₀ ?_,mul_left_cancel₀ hq₀ ?_⟩
  · rw [hV]
    linear_combination hY'
  · linear_combination hZ'

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000
theorem cubic_double_unique {d a b c R S : K[X]} (hd : d≠0)
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hs : d*S^3+a*S^2+b*S+c=0) (hs' : 3*d*S^2+2*a*S+b=0) : R=S := by
  let φ := algebraMap K[X] (RatFunc K)
  let Δ := cubicDisc (φ d) (φ a) (φ b) (φ c)
  letI : CharP (RatFunc K) 2130706433 :=
    charP_of_injective_ringHom (RatFunc.C (K:=K)).injective _
  have hcoef : Δ.coeff 3=φ d := by
    simp [Δ,cubicDisc,C_mul_X_pow_eq_monomial]
  have hΔ : Δ≠0 := by
    intro hz
    rw [hz,coeff_zero] at hcoef
    exact RatFunc.algebraMap_ne_zero hd hcoef.symm
  have hdeg : Δ.natDegree≤3 := by
    unfold Δ cubicDisc
    exact (natDegree_add_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
        (max_le ((natDegree_C_mul_le ..).trans (by simp)) ((natDegree_C_mul_le ..).trans (by simp))))
        ((natDegree_C_mul_le ..).trans (by simp)))) (by simp))
  have he (V : K[X]) (h : d*V^3+a*V^2+b*V+c=0) : Δ.eval (φ V)=0 := by
    simp only [Δ,cubicDisc,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    simpa only [map_mul,map_add,map_pow,map_zero] using congrArg φ h
  have he' (V : K[X]) (h : 3*d*V^2+2*a*V+b=0) : Δ.derivative.eval (φ V)=0 := by
    simp only [Δ,cubicDisc,derivative_add,derivative_mul,derivative_pow,derivative_C,
      derivative_X,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_natCast,eval_ofNat,
      eval_zero,eval_one,one_mul,mul_one,zero_mul,zero_add,add_zero]
    have he := congrArg φ h
    simp only [map_mul,map_add,map_pow,map_zero,map_ofNat] at he
    linear_combination he
  exact RatFunc.algebraMap_injective K (repeated_root_unique hΔ hdeg
    (he R hr) (he' R hr') (he S hs) (he' S hs'))

theorem cubic_double_stable (τ : K →+* K) {d a b c R : K[X]} {z : K}
    (hz : z≠0) (hd : d≠0)
    (hsd : d.map τ=C z^2*d) (hsa : a.map τ=C z^2*a)
    (hsb : b.map τ=C z^2*b) (hsc : c.map τ=C z^2*c)
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0) :
    R.map τ=R := by
  have h₀ := congrArg (mapRingHom τ) hr
  have h₁ := congrArg (mapRingHom τ) hr'
  simp only [coe_mapRingHom,map_mul,map_add,map_pow,map_zero,map_ofNat,hsd,hsa,hsb,hsc] at h₀ h₁
  have hs : d*(R.map τ)^3+a*(R.map τ)^2+b*R.map τ+c=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr hz))
    rw [mul_zero]
    linear_combination h₀
  have hs' : 3*d*(R.map τ)^2+2*a*R.map τ+b=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr hz))
    rw [mul_zero]
    linear_combination h₁
  exact cubic_double_unique hd hs hs' hr hr'

end Aster71.Plane.QuadTaylor.Singular
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
variable {d ds dt : Derivation ℤ K K} {w c k : K} {A B V W U T F «Y» r : K[X]}
set_option maxHeartbeats 1900000
structure Basis (V W U T «Y» A B : K[X]) (w : K) : Prop where
  nonzero : w≠0
  left : V=«Y»+A*C w+B*C w⁻¹
  right : W=«Y»+A+B
  up : U=A*C w-B*C w⁻¹
  down : T=B-A

private theorem half (F : K[X]) : 2*(F*C (2:K)⁻¹)=F := by
  have h : 2*C (2:K)⁻¹=1 := by rw [←map_ofNat C 2,←map_mul,mul_inv_cancel₀ two_ne,map_one]
  linear_combination F*h

theorem make_basis (h₁ : c-1≠0) (h₂ : c+1≠0)
    (hl : U-T=C c*(V-W)) (hr : C c*(U+T)=V+W-2*«Y») :
    ∃ A B : K[X], Basis V W U T «Y» A B ((c+1)/(c-1)) := by
  let A := (W-«Y»-T)*C (2:K)⁻¹
  let B := (W-«Y»+T)*C (2:K)⁻¹
  let w := (c+1)/(c-1)
  have ha : 2*A=W-«Y»-T := half _
  have hb : 2*B=W-«Y»+T := half _
  have hm : C (c-1)=C c-1 := by simp
  have hp : C (c+1)=C c+1 := by simp
  have hx : 2*(A*C w)=V-«Y»+U := by
    apply mul_right_cancel₀ (C_ne_zero.mpr h₁)
    rw [mul_assoc 2,mul_assoc A,←map_mul,show w*(c-1)=c+1 from div_mul_cancel₀ _ h₁,hm,hp]
    linear_combination (C c+1)*ha+hl-hr
  have hy : 2*(B*C w⁻¹)=V-«Y»-U := by
    apply mul_right_cancel₀ (C_ne_zero.mpr h₂)
    rw [mul_assoc 2,mul_assoc B,←map_mul,
       show w⁻¹*(c+1)=c-1 by unfold w;rw [inv_div,div_mul_cancel₀ _ h₂],hm,hp]
    linear_combination (C c-1)*hb+hl+hr
  refine ⟨A,B,div_ne_zero h₂ h₁,?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ two_poly
  · linear_combination -hx-hy
  · linear_combination -ha-hb
  · linear_combination -hx+hy
  · linear_combination ha-hb

theorem Basis.static_left (p : Basis V W U T «Y» A B w)
    (hy : dc d «Y»=0) (hw : dc d W=0) (ht : dc d T=0) :
    dc d A=0 ∧ dc d B=0 := by
  rw [p.right,map_add,map_add,hy] at hw
  rw [p.down,map_sub] at ht
  constructor <;> apply mul_left_cancel₀ two_poly
  · linear_combination hw-ht
  · linear_combination hw+ht

theorem Basis.static_right (p : Basis V W U T «Y» A B w)
    (hy : dc d «Y»=0) (hv : dc d V=0) (hu : dc d U=0)
    (hk : d w= -k*w) :
    dc d A=C k*A ∧ dc d B= -C k*B := by
  have ha : dc d (A*C w)=0 := by
    rw [p.left,map_add,map_add,hy] at hv
    rw [p.up,map_sub] at hu
    apply mul_left_cancel₀ two_poly
    linear_combination hv+hu
  have hb : dc d (B*C w⁻¹)=0 := by
    rw [p.left,map_add,map_add,hy] at hv
    rw [p.up,map_sub] at hu
    apply mul_left_cancel₀ two_poly
    linear_combination hv-hu
  have hc : d w⁻¹=k*w⁻¹ := by
    have h := congrArg d (mul_inv_cancel₀ p.nonzero)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hk,Derivation.map_one_eq_zero] at h
    apply mul_left_cancel₀ p.nonzero
    linear_combination h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dc_C,hk,map_mul,map_neg] at ha
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dc_C,hc,map_mul] at hb
  constructor
  · apply mul_right_cancel₀ (C_ne_zero.mpr p.nonzero)
    linear_combination ha
  · apply mul_right_cancel₀ (C_ne_zero.mpr (inv_ne_zero p.nonzero))
    linear_combination hb

omit [CharP K 2130706433] in
theorem Basis.moving (p : Basis V W U T «Y» A B w)
    (hF : F=A*C w^2-B) (ha : ¬IsUnit F)
    (hp : IsCoprime (V-W) (r*U+r*T)) : ¬F∣A := by
  intro hd
  have hb : F∣B := by
    convert dvd_sub (dvd_mul_of_dvd_left hd (C w^2)) (dvd_refl F) using 1
    rw [hF];ring
  apply ha
  apply hp.isUnit_of_dvd'
  · rw [p.left,p.right]
    convert dvd_sub (dvd_add (dvd_mul_of_dvd_left hd (C w))
      (dvd_mul_of_dvd_left hb (C w⁻¹))) (dvd_add hd hb) using 1
    ring
  · rw [p.up,p.down]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub
      (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hb _)) _) (dvd_mul_of_dvd_right (dvd_sub hb hd) _)

end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option maxHeartbeats 1500000
namespace Flat
variable {K : Type} [Field K] [CharP K 2130706433]
variable {dx dy ds dt : Derivation ℤ K K} {w a A b B r R k : K}

def Comm (D E : Derivation ℤ K K) := ∀ u, D (E u)=E (D u)

private theorem separate {p q f : K} (hw : ds w≠0)
    (hp : ds p=0) (hq : ds q=0) (hf : ds f=0)
    (he : p*w^2+q*w+f=0) : p=0 ∧ f=0 := by
  have h₁ : p*(w+w)+q=0 := by
    apply mul_right_cancel₀ hw
    have h := congrArg ds he
    simp only [map_add,pow_two,Derivation.leibniz,smul_eq_mul,hp,hq,hf,map_zero] at h
    linear_combination h
  have h₂ : p=0 := by
    apply mul_right_cancel₀ (mul_ne_zero two_ne hw)
    have h := congrArg ds h₁
    simp only [map_add,Derivation.leibniz,smul_eq_mul,hp,hq,map_zero] at h
    linear_combination h
  simp [h₂] at h₁
  exact ⟨h₂,by simpa [h₂,h₁] using he⟩

structure Axis (D ds dt : Derivation ℤ K K) (w k a b r : K) : Prop where
  equation : D w= -a*w^2+(a-b+2*r)*w+b
  sa : ds a=0
  sb : ds b=0
  sr : ds r=0
  ta : dt a=k*a
  tb : dt b= -k*b
  tr : dt r=0
  seen : Comm ds D
  twin : Comm dt D

theorem Axis.live (x : Axis dx ds dt w k a b r) (hs : ds w≠0) (hr : r≠0) : dx w≠0 := by
  intro he
  have h₂ : ds 2=0 := by rw [show (2:K)=1+1 by ring];simp
  have hh := x.equation.symm.trans he
  have ht := separate hs (he:=hh) (by simp [x.sa]) (by
    simp [Derivation.leibniz,h₂,x.sa,x.sb,x.sr]) x.sb
  have ha : a=0 := neg_eq_zero.mp ht.1
  have hw : w≠0 := fun h => hs (by rw [h,map_zero])
  apply mul_ne_zero (mul_ne_zero two_ne hr) hw
  simpa [ha,ht.2] using hh

private theorem Axis.variation (x : Axis dx ds dt w k a b r) (hw : w≠0) (ht : dt w= -k*w) :
    dx k= -(a+b)*k := by
  apply mul_right_cancel₀ hw
  have h := x.twin w
  rw [x.equation,ht] at h
  simp only [map_add,map_sub,pow_two,Derivation.leibniz,smul_eq_mul,map_neg,
    x.ta,x.tb,x.tr,ht,x.equation,show dt 2=0 by rw [show (2:K)=1+1 by ring];simp] at h
  linear_combination h

theorem parallel (x : Axis dx ds dt w k a b r) (y : Axis dy ds dt w k A B R)
    (hxy : Comm dx dy) (hw : w≠0) (hk : k≠0) (hs : ds w≠0) (ht : dt w= -k*w) :
    a*R=A*r ∧ b*R=B*r := by
  let l := a-b+2*r
  let L := A-B+2*R
  have hx : dx w= -a*w^2+l*w+b := x.equation
  have hy : dy w= -A*w^2+L*w+B := y.equation
  have h₁ : (dy a-dx A+a*L-A*l)*w^2+(dx L-dy l+2*a*B-2*A*b)*w+
      (dx B-dy b+L*b-l*B)=0 := by
    have h := hxy w
    rw [hy,hx] at h
    simp only [map_add,pow_two,Derivation.leibniz,smul_eq_mul,map_neg,
      show dx w= -a*(w*w)+l*w+b by rw [hx,pow_two],
      show dy w= -A*(w*w)+L*w+B by rw [hy,pow_two]] at h
    linear_combination h
  have h₂ : ds 2=0 := by rw [show (2:K)=1+1 by ring];simp
  have hl : ds l=0 := by simp [l,Derivation.leibniz,x.sa,x.sb,x.sr,h₂]
  have hL : ds L=0 := by simp [L,Derivation.leibniz,y.sa,y.sb,y.sr,h₂]
  have hp := separate hs (he:=h₁)
  have h₃ := hp (by simp [Derivation.leibniz,x.seen _,y.seen _,x.sa,y.sa,hl,hL])
    (by simp [Derivation.leibniz,x.seen _,y.seen _,x.sa,y.sa,x.sb,y.sb,hl,hL,h₂])
    (by simp [Derivation.leibniz,x.seen _,y.seen _,x.sb,y.sb,hl,hL])
  have h₄ : dx A+dx B=dy a+dy b := by
    apply mul_right_cancel₀ hk
    have h := hxy k
    simp only [x.variation hw ht,y.variation hw ht,map_add,Derivation.leibniz,smul_eq_mul,map_neg] at h
    linear_combination -h
  have h₅ : (a-b)*R=(A-B)*r := by
    apply mul_left_cancel₀ two_ne
    unfold l L at h₃
    linear_combination h₃.1-h₃.2+h₄
  have h₆ : (a+b)*R=(A+B)*r := by
    apply mul_left_cancel₀ hk
    have h := congrArg dt h₅
    simp only [Derivation.leibniz,smul_eq_mul,map_sub,x.ta,x.tb,x.tr,y.ta,y.tb,y.tr] at h
    linear_combination h
  constructor <;> apply mul_left_cancel₀ two_ne
  · linear_combination h₅+h₆
  · linear_combination h₆-h₅

end Flat
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Vanish
open QuadTaylor.Singular.Fine.Arrow (BasisPair)
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {Γ : Finset k} {S T : k → k} {D N : Four k}
    {U V R W : Polynomial k} {σ : k →+* k}
open Fiber Polynomial
def Family (U V : Polynomial k) :=
  U ≠ 0 ∧ U.natDegree ≤ 359 ∧ V.natDegree ≤ 359 ∧
  ((U=1 ∧ V=«X») ∨ ∃ c d : k, U.eval c = 1 ∧ V.eval c = 0 ∧ U.eval d = 0 ∧ V.eval d = 1)

theorem tag_family (hU : BasisPair U V) :
    Family (if V=0 then 1 else U) (if V=0 then «X» else V) := by
  by_cases h : V=0
  · simp [h,Family]
  rw [if_neg h,if_neg h]
  exact ⟨hU.1,hU.2.1,hU.2.2.1,Or.inr (hU.2.2.2.resolve_left h)⟩

open Polynomial Finset
open MvPolynomial (degreeOf)
local notation "meval" => MvPolynomial.eval

private theorem collapse (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hU : Family U V) (hR : Family R W)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0)
    (hS : ∀ z∈Γ,S z = V.eval z / U.eval z)
    (hT : ∀ z∈Γ,T z = W.eval (σ z) / R.eval (σ z))
    (F : Bi k) (hF : ∀ i, degreeOf i F ≤ 1)
    (hz : ∀ z∈Γ,meval ![S z,T z] F = 0) (hΓ : 359*(2130706433+1) < Γ.card) :
    lift F (U.comp («X»^2130706433)) (V.comp («X»^2130706433)) R W = 0 := by
  by_contra hn
  apply hΓ.not_ge
  rw [← card_image_of_injective Γ σ.injective]
  refine (card_le_degree_of_subset_roots (p:=lift F (U.comp («X»^2130706433))
      (V.comp («X»^2130706433)) R W) ?_).trans
    (lift_degree (n:=359*2130706433) (m:=359) _ ?_ ?_ hR.2.1 hR.2.2.1)
  · intro t ht
    obtain ⟨z,h,rfl⟩ := mem_image.mp ht
    have he (P : Polynomial k) : (P.comp («X»^2130706433)).eval (σ z) = P.eval z := by
      rw [eval_comp,eval_pow,eval_X,hσ]
    rw [mem_roots hn,IsRoot.def,lift_eval F hF _ (by rw [he];exact hu z h) (hr z h),
      he,he,← hS z h,← hT z h,hz z h,mul_zero]
  · rw [natDegree_comp,natDegree_X_pow]
    exact Nat.mul_le_mul_right _ hU.2.1
  · rw [natDegree_comp,natDegree_X_pow]
    exact Nat.mul_le_mul_right _ hU.2.2.1

private theorem freeze [CharP k 2130706433] (hσ : ∀ z, σ z ^ 2130706433 = z)
    (P : Polynomial k) (x : k) :
    («X» - C (σ x)) ^ 2130706433 ∣ P.comp («X»^2130706433) - C (P.eval x) := by
  letI : Fact (Nat.Prime 2130706433) :=
    ⟨(CharP.char_is_prime_or_zero k 2130706433).resolve_right Dp⟩
  have he := map_dvd (compRingHom («X»^2130706433)) (X_sub_C_dvd_sub_C_eval (p:=P) (a:=x))
  rw [map_sub,map_sub] at he
  change «X».comp («X»^2130706433) - (C x).comp («X»^2130706433) ∣
    P.comp («X»^2130706433) - (C (P.eval x)).comp («X»^2130706433) at he
  rw [X_comp,C_comp,C_comp] at he
  rw [sub_pow_char,←map_pow,hσ]
  exact he

/-- Modulo a high power of the local parameter, the first pair is constant.
The remaining polynomial has degree at most 359, so it vanishes identically. -/
private theorem freeze_lift [CharP k 2130706433] (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hR : Family R W) (F : Bi k)
    (h : lift F (U.comp («X»^2130706433)) (V.comp («X»^2130706433)) R W = 0) (x : k) :
    lift F (C (U.eval x)) (C (V.eval x)) R W = 0 := by
  have hd : («X»-C (σ x))^2130706433 ∣
      lift F (U.comp («X»^2130706433)) (V.comp («X»^2130706433)) R W -
      lift F (C (U.eval x)) (C (V.eval x)) R W := by
    rw [lift,lift,← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun d hd => ?_
    rw [← mul_sub,←sub_mul]
    refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
    split
    · exact freeze hσ U x
    exact freeze hσ V x
  rw [h,zero_sub,dvd_neg] at hd
  by_contra hn
  have he := (natDegree_le_of_dvd hd hn).trans
    (lift_degree (n:=0) (m:=359) _ (by simp) (by simp) hR.2.1 hR.2.2.1)
  rw [natDegree_pow,natDegree_X_sub_C] at he
  omega

private def value (F : Bi k) (u v r w : k) : k :=
  ∑ d ∈ F.support, F.coeff d * ((if d 0 = 0 then u else v) * (if d 1 = 0 then r else w))

private theorem value_eval (F : Bi k) (U V R W : Polynomial k) (t : k) :
    (lift F U V R W).eval t = value F (U.eval t) (V.eval t) (R.eval t) (W.eval t) := by
  rw [lift,eval_finsetSum,value]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

private theorem value_left (F : Bi k) (u v r w : k) :
    value F u v r w = u * value F 1 0 r w + v * value F 0 1 r w := by
  simp only [value,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

private theorem value_right (F : Bi k) (u v r w : k) :
    value F u v r w = r * value F u v 1 0 + w * value F u v 0 1 := by
  simp only [value,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

private theorem pair_zero (hU : Family U V)
    (f : k → k → k) (hf : ∀ u v, f u v = u*f 1 0 + v*f 0 1)
    (h : ∀ a, f (U.eval a) (V.eval a) = 0) (x : k) :
    f 1 x = 0 := by
  rcases hU.2.2.2 with ⟨h₁,h₂⟩ | ⟨c,d,hc,hc',hd,hd'⟩
  · simpa [h₁,h₂] using h x
  have he := h c
  have he' := h d
  rw [hc,hc'] at he
  rw [hd,hd'] at he'
  rw [hf,he,he',mul_zero,mul_zero,zero_add]

theorem tag_identity [CharP k 2130706433] (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hU : Family U V) (hR : Family R W)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0)
    (hS : ∀ z∈Γ,S z = V.eval z / U.eval z)
    (hT : ∀ z∈Γ,T z = W.eval (σ z) / R.eval (σ z))
    (F : Bi k) (hF : ∀ i, degreeOf i F ≤ 1)
    (hz : ∀ z∈Γ,meval ![S z,T z] F = 0) (hΓ : 359*(2130706433+1) < Γ.card)
    (x y : k) :
    meval ![x,y] F = 0 := by
  have hall (a b : k) : value F (U.eval a) (V.eval a) (R.eval b) (W.eval b) = 0 := by
    have e := freeze_lift hσ hR F (collapse hσ hU hR hu hr hS hT F hF hz hΓ) a
    have he := congrArg (Polynomial.eval b) e
    rwa [value_eval,eval_C,eval_C,eval_zero] at he
  have he : value F 1 x 1 y = 0 := by
    refine pair_zero hU (fun u v => value F u v 1 y)
      (fun u v => value_left F u v 1 y) ?_ x
    intro a
    exact pair_zero hR _ (value_right F _ _) (hall a) y
  have em := lift_eval (U:=1) (V:=C x) (R:=1) (W:=C y) F hF 0 (by simp) (by simp)
  rw [value_eval,eval_one,eval_C,eval_C,he,one_mul,one_mul,div_one,div_one] at em
  exact em.symm

theorem tags [CharP k 2130706433] (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hU : BasisPair U V) (hR : BasisPair R W)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0)
    (hS : ∀ z∈Γ,S z = if V=0 then z else V.eval z / U.eval z)
    (hT : ∀ z∈Γ,T z = if W=0 then σ z else W.eval (σ z) / R.eval (σ z))
    (F : Bi k) (hF : ∀ i, degreeOf i F ≤ 1)
    (hz : ∀ z∈Γ,meval ![S z,T z] F = 0) (hΓ : 359*(2130706433+1) < Γ.card)
    (x y : k) : meval ![x,y] F = 0 := by
  refine tag_identity hσ (tag_family hU) (tag_family hR) ?_ ?_ ?_ ?_ F hF hz hΓ x y
  · intro z h; by_cases e : V=0 <;> simp [e,hu z h]
  · intro z h; by_cases e : W=0 <;> simp [e,hr z h]
  · intro z h; rw [hS z h]; by_cases e : V=0 <;> simp [e]
  · intro z h; rw [hT z h]; by_cases e : W=0 <;> simp [e]
end Aster71.Plane.Cubic.Grid.Vanish
end
