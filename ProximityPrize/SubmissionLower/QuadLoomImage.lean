import ProximityPrize.SubmissionLower.QuadThinTags
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Multiplicity
import ProximityPrize.SubmissionLower.QuadPoleCancel
import ProximityPrize.SubmissionLower.QuadArrowRow
import ProximityPrize.SubmissionLower.QuadDualPencil
import ProximityPrize.SubmissionLower.QuadQuarticFinish
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.KummerPolynomial
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadArrowDPair
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import ProximityPrize.SubmissionLower.QuadLabelCubicLog
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import ProximityPrize.SubmissionLower.QuadHarmonic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import ProximityPrize.SubmissionLower.QuadReliefGrade
import Mathlib.Algebra.BigOperators.Fin
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Coprime.Lemmas
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open FormalFlow MvPolynomial
variable {k : Type} [Field k]
variable {a q E A B b c P Q G T J : Form k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def crown (E A B a q : Form k) : Form k :=
  2*E*(q*pderiv 1 a + 2*a^2-a*pderiv 1 q)+A*a*q+B*q^2

theorem crown_cancel (E A B a q G : Form k) :
    crown E A B (G*a) (G*q)=G^2*crown E A B a q := by
  unfold crown
  rw [pderiv_mul,pderiv_mul]
  ring

theorem square_div {t r u : Form k} (h : u^2=t^3*r) : t∣u := by
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp
  rw [h,show t^3=t^2*t from pow_succ t 2,mul_assoc]
  exact dvd_mul_right ..

theorem crown_div (h : (crown E A B a q)^2=q^3*(b*a+c*q))
    (hr : IsRelPrime a q) : q∣2*E*(2*a-pderiv 1 q) := by
  obtain ⟨Z₀,hz⟩ := square_div h
  apply hr.symm.dvd_of_dvd_mul_left
  refine ⟨Z₀-2*E*pderiv 1 a-A*a-B*q,?_⟩
  unfold crown at hz
  linear_combination hz

theorem common_div (hq : q≠0) (ha : IsRelPrime a q)
    (h : (crown E A B (G*a) (G*q))^2=(G*q)^3*(b*(G*a)+c*(G*q)))
    (hG : G≠0) (ht : G*q∣2*E*(2*(G*a)-pderiv 1 (G*q))) :
    q∣2*E*(2*a-pderiv 1 q) ∧ G∣2*E*pderiv 1 G := by
  have h' : (crown E A B a q)^2=q^3*(b*a+c*q) := by
    rw [crown_cancel] at h
    apply mul_left_cancel₀ (pow_ne_zero 4 hG)
    linear_combination h
  have hd := crown_div h' ha
  refine ⟨hd,?_⟩
  obtain ⟨U,hU⟩ := hd
  obtain ⟨V,hV⟩ := ht
  refine ⟨U-V,?_⟩
  rw [pderiv_mul] at hV
  apply mul_left_cancel₀ hq
  linear_combination G*hU-hV

theorem prime_label (F : Form k) (hF : 0 < degreeOf 3 F) :
    ∃ T : Form k, Prime T ∧ T ∣ F ∧ 0 < degreeOf 3 T := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hF
  | unit U hU =>
    obtain ⟨c,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hU
    simp at hF
  | mul U T hU hT ih =>
    by_cases hpos : 0 < degreeOf 3 T
    · exact ⟨T,hT.prime,dvd_mul_right _ _,hpos⟩
    rw [degreeOf_mul_eq hT.ne_zero hU] at hF
    obtain ⟨V,hV,hVU,hdeg⟩ := ih (by omega)
    exact ⟨V,hV,dvd_mul_of_dvd_right hVU _,hdeg⟩

theorem prime_double (ht : Prime T) (hd : T∣Q) (hn : Q≠0)
    (h : J^2=Q^3*(b*P+c*Q)) (hp : ¬T∣P) (hb : ¬T∣b) : T^2∣Q := by
  obtain ⟨Z₀,hZ⟩ := square_div h
  have h₀ : Z₀^2=Q*(b*P+c*Q) := by
    rw [hZ] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination h
  have hz := ht.dvd_of_dvd_pow (show T∣Z₀^2 by rw [h₀];exact dvd_mul_of_dvd_left hd _)
  have hd' : ¬T∣b*P+c*Q := fun e =>
    hp ((ht.dvd_mul.mp ((dvd_add_left (dvd_mul_of_dvd_right hd c)).mp e)).resolve_left hb)
  have hrel := ht.irreducible.isRelPrime_iff_not_dvd.mpr hd'
  apply hrel.pow_left.dvd_of_dvd_mul_right
  rw [←h₀];exact pow_dvd_pow_of_dvd hz 2

variable [CharP k 2130706433]

theorem deriv_factor (ht : Prime T) (hT : 0<degreeOf 3 T)
    (hd : T∣G) (hn : G≠0) (hg : degreeOf 3 G<2130706433)
    (he : ¬T∣E) (h : G∣E*pderiv 1 G) : T∣pderiv 1 T := by
  have bound {n : ℕ} (hx : T^n∣G) : n≤degreeOf 3 G := by
    obtain ⟨R,hR⟩ := hx
    have hR' := right_ne_zero_of_mul (show T^n*R≠0 from hR ▸ hn)
    rw [hR,degreeOf_mul_eq (pow_ne_zero n ht.ne_zero) hR',degreeOf_pow_eq _ _ _ ht.ne_zero]
    exact (Nat.le_mul_of_pos_right _ hT).trans (Nat.le_add_right ..)
  have hf : FiniteMultiplicity T G := ⟨degreeOf 3 G,fun e => (Nat.lt_succ_self _).not_ge (bound e)⟩
  obtain ⟨U,hU,hne⟩ := hf.exists_eq_pow_mul_and_not_dvd
  cases hm : multiplicity T G with
  | zero => rw [hm,pow_zero,one_mul] at hU; exact (hne (hU ▸ hd)).elim
  | succ n =>
    rw [hm] at hU
    have hw : n+1≤degreeOf 3 G := bound ⟨U,hU⟩
    have hz : ((n+1:ℕ):k)≠0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
      exact fun e => (Nat.lt_of_le_of_lt hw hg).not_ge (Nat.le_of_dvd (Nat.succ_pos _) e)
    have hz' : IsUnit ((↑(n+1:ℕ)):Form k) := by
      rw [←map_natCast C]
      exact (isUnit_iff_ne_zero.mpr hz).map _
    obtain ⟨V,hV⟩ := h
    rw [hU,pderiv_mul,pderiv_pow,Nat.add_sub_cancel] at hV
    have hd' : T∣E*(U*(↑(n+1:ℕ)*pderiv 1 T)) := by
      refine ⟨U*V-E*pderiv 1 U,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero n ht.ne_zero)
      linear_combination hV
    have h' := (ht.dvd_mul.mp ((ht.dvd_mul.mp hd').resolve_left he)).resolve_left hne
    exact (ht.dvd_mul.mp h').resolve_left (fun e => ht.not_unit (isUnit_of_dvd_unit e hz'))

end
section
set_option linter.all false
open FormalFlow MvPolynomial
variable {k : Type} [Field k] [CharP k 2130706433]
variable {a q E A B b c P Q G T J r s : Form k}
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000
theorem two_unit : IsUnit (2 : Form k) := by
  rw [←map_ofNat C 2];exact (isUnit_iff_ne_zero.mpr two_ne).map _

theorem low_denominator (hq : q≠0) (ha : IsRelPrime a q) (hp : IsRelPrime P (G*q))
    (hG : G≠0) (hg : degreeOf 3 (G*q)<2130706433)
    (he : degreeOf 3 E=0) (hE : E≠0) (hb : degreeOf 3 b=0) (hB : b≠0)
    (h : J^2=(G*q)^3*(b*P+c*(G*q)))
    (hs : (crown E A B (G*a) (G*q))^2=(G*q)^3*(r*(G*a)+s*(G*q)))
    (hd : G*q∣2*E*(2*(G*a)-pderiv 1 (G*q))) : degreeOf 3 q=0 := by
  obtain ⟨hd₁,hd₂⟩ := common_div hq ha hs hG hd
  by_contra! hz
  obtain ⟨T,hT,hq',ht⟩ := prime_label q (Nat.pos_of_ne_zero hz)
  have hnE : ¬T∣2*E := fun e => PoleChart.not_dvd_label_free ht he hE (two_unit.dvd_mul_left.mp e)
  have h₁ : ¬T∣pderiv 1 q := by
    intro e
    apply hT.not_unit
    have h₁ := (hT.dvd_mul.mp (dvd_trans hq' hd₁)).resolve_left hnE
    exact ha (two_unit.dvd_mul_left.mp ((dvd_sub_left e).mp h₁)) hq'
  obtain ⟨D,hD⟩ := hq'
  have hf : T∣G*q := dvd_mul_of_dvd_right ⟨_,hD⟩ _
  have hT₂ : T^2∣G*q := prime_double hT hf (mul_ne_zero hG hq) h
    (fun htp => hT.not_unit (hp htp hf)) (PoleChart.not_dvd_label_free ht hb hB)
  rw [hD,pow_two,mul_left_comm,mul_dvd_mul_iff_left hT.ne_zero] at hT₂
  have hD' : ¬T∣D := by
    rintro ⟨V,hV⟩
    apply h₁
    rw [hD,hV,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_right ..)
  have hdG := (hT.dvd_mul.mp hT₂).resolve_right hD'
  rw [degreeOf_mul_eq hG hq] at hg
  have ht' := deriv_factor hT ht hdG hG (by omega) hnE hd₂
  apply h₁
  rw [hD,pderiv_mul]
  exact dvd_add (dvd_mul_of_dvd_left ht' _) (dvd_mul_right ..)

theorem low_numerator (hq : q≠0) (hq' : degreeOf 3 q=0)
    (he : degreeOf 3 E=0) (hE : E≠0) (hA : degreeOf 3 A=0) (hB : degreeOf 3 B=0)
    (hr : degreeOf 3 r=0) (hs : degreeOf 3 s=0)
    (h : (crown E A B a q)^2=q^3*(r*a+s*q)) : degreeOf 3 a=0 := by
  by_contra! hz
  have ha : a≠0 := fun e => hz (by rw [e,degreeOf_zero])
  let top := 2*E*(2*a^2)
  let rest := 2*E*(q*pderiv 1 a-a*pderiv 1 q)+A*a*q+B*q^2
  have h₂ : (2:Form k)≠0 := two_unit.ne_zero
  have hd₂ : degreeOf 3 (2:Form k)=0 := by rw [←map_ofNat C 2,degreeOf_C]
  have hd : degreeOf 3 top=2*degreeOf 3 a := by
    unfold top
    rw [degreeOf_mul_eq (mul_ne_zero h₂ hE) (mul_ne_zero h₂ (pow_ne_zero _ ha)),
      degreeOf_mul_eq h₂ hE,degreeOf_mul_eq h₂ (pow_ne_zero _ ha),hd₂,he,
      degreeOf_pow_eq _ _ _ ha];omega
  have ht : degreeOf 3 rest≤degreeOf 3 a := by
    have he' := degreeOf_mul_le 3 (2:Form k) E
    have hm := PoleChart.partial_degree 3 1 a
    have hn := PoleChart.partial_degree 3 1 q
    have hu : degreeOf 3 (q*pderiv 1 a-a*pderiv 1 q)≤degreeOf 3 a :=
      (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans (by omega))
        ((degreeOf_mul_le ..).trans (by omega)))
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))) ((degreeOf_mul_le ..).trans ?_))
    · omega
    · have := degreeOf_mul_le 3 A a;omega
    · have := degreeOf_pow_le 3 q 2;omega
  have hv : degreeOf 3 (crown E A B a q)=2*degreeOf 3 a := by
    rw [show crown E A B a q=top+rest by unfold crown top rest;ring,
      degreeOf_add_eq_of_degreeOf_lt (show degreeOf 3 rest<degreeOf 3 top by omega),hd]
  have hn : crown E A B a q≠0 := by intro e;rw [e,degreeOf_zero] at hv;omega
  have hu : degreeOf 3 (r*a+s*q)≤degreeOf 3 a :=
    (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans (by omega))
      ((degreeOf_mul_le ..).trans (by omega)))
  have ht' := degreeOf_mul_le 3 (q^3) (r*a+s*q)
  rw [←h,degreeOf_pow_eq _ _ _ hn,hv,degreeOf_pow_eq _ _ _ hq] at ht'
  omega

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open FormalFlow MvPolynomial
variable {k : Type} [Field k] {F P Q : Form k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private def raw : Polynomial k →+* Form k := Polynomial.eval₂RingHom C (MvPolynomial.X 0)

private theorem raw_degree (c : Polynomial k) : degreeOf 2 (raw c)=0 := by
  apply Nat.eq_zero_of_le_zero
  induction c using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact (degreeOf_add_le _ _ _).trans (max_le ha hb)
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial]
    have hC : raw (Polynomial.C a) = C a := by simp [raw]
    have hX : raw (Polynomial.X : Polynomial k) = MvPolynomial.X 0 := by simp [raw]
    rw [map_mul,map_pow,hC,hX]
    apply (degreeOf_mul_le ..).trans
    rw [degreeOf_C,zero_add]
    exact (degreeOf_pow_le ..).trans (by simp [degreeOf_X])

theorem low_bound {H : MvPolynomial (Fin 4) (Polynomial k)}
    (hw : weightedTotalDegree Fin.val H≤6) {i j n : ℕ} (hd : 6≤n+2*i+3*j) :
    degreeOf 2 (part H i j)≤n := by
  change degreeOf 2 (∑ d ∈ H.support, if d 2=i ∧ d 3=j then
    raw (H.coeff d)*MvPolynomial.X 1^d 0*MvPolynomial.X 2^d 1 else 0) ≤n
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun d he => ?_)
  split
  · have h : Finsupp.weight Fin.val d ≤6 := (le_weightedTotalDegree _ he).trans hw
    rw [Finsupp.weight_eq_sum] at h
    simp [Fin.sum_univ_succ,smul_eq_mul] at h
    apply (degreeOf_mul_le ..).trans
    apply (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add
      (raw_degree _).le (degreeOf_pow_le ..))) (degreeOf_pow_le ..)).trans
    simp [degreeOf_X]; omega
  simp

theorem pack_bound (P : Form k) : (pack 3 P).natDegree≤degreeOf 2 P := by
  let L := FractionRing (Form k)
  let m := algebraMap (Form k) L
  rw [←column_width (show Function.Injective m from IsFractionRing.injective ..)]
  exact column_bound ..

theorem pack_free (h : degreeOf 2 P=0) : pack 3 P=Polynomial.C P := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((pack_bound P).trans_eq h))
  have ht := pack_back P
  rw [he,Polynomial.eval_C] at ht
  exact he.trans (congrArg Polynomial.C ht)

theorem pack_velocity (P : Form k) :
    pack 3 (pderiv 2 P) = Polynomial.derivative (pack 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pack]
  | add A B ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X A r ha =>
    have hx : pack 3 (pderiv 2 (MvPolynomial.X r))=Polynomial.derivative (pack 3 (MvPolynomial.X r : Form k)) := by
      fin_cases r <;> simp [pack,pderiv_X,Pi.single_apply]
    rw [pderiv_mul,map_add,map_mul,map_mul,ha,hx,map_mul,Polynomial.derivative_mul]

theorem pack_horizontal (P : Form k) (j : Fin 4) (hj : j=0 ∨ j=1) (n : ℕ) :
    (pack 3 (pderiv j P)).coeff n = pderiv j ((pack 3 P).coeff n) := by
  induction P using MvPolynomial.induction_on generalizing n with
  | C c =>
    simp only [pack,pderiv_C,map_zero,Polynomial.coeff_zero,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C]
    split <;> simp
  | add A B ha hb => rw [map_add,map_add,map_add,Polynomial.coeff_add,Polynomial.coeff_add,ha,hb,map_add]
  | mul_X A r ha =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.coeff_add]
    cases n <;> rcases hj with rfl|rfl <;> fin_cases r <;>
      simp [pderiv_X,Pi.single_apply,show ∀ i : Fin 4, pack 3 (MvPolynomial.X i : Form k)=
        ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),Polynomial.X,Polynomial.C (MvPolynomial.X 3)] i by
          intro i;fin_cases i <;>simp [pack],
        Polynomial.coeff_mul_C,Polynomial.coeff_mul_X,ha,pderiv_mul] <;> ring

theorem axis_derivative (Q : Form k) (hq : degreeOf 2 Q=0) :
    pack 3 (Rank.side Q)=Polynomial.C (pderiv 0 Q)+Polynomial.X*Polynomial.C (pderiv 1 Q) := by
  have hd (i : Fin 4) : degreeOf 2 (pderiv i Q)=0 :=
    Nat.eq_zero_of_le_zero ((PoleChart.partial_degree ..).trans_eq hq)
  rw [Rank.side,map_add,map_mul,pack_free (hd _),pack_free (hd _)]
  simp [pack]

theorem pulse_factor (hq : degreeOf 2 Q=0) (h : IsRelPrime P Q)
    {E A B b c : Form k} (hE : degreeOf 2 E=0)
    (he : (2*E*pulse P Q+A*P*Q+B*Q^2)^2=Q^3*(b*P+c*Q)) :
    Q∣2*E*(2*(pack 3 P).coeff 2-pderiv 1 Q) := by
  have hz : Q∣2*E*(pderiv 2 P-Rank.side Q) := by
    obtain ⟨D,hD⟩ := square_div he
    apply h.symm.dvd_of_dvd_mul_left
    refine ⟨D-2*E*Rank.side P-A*P-B*Q,?_⟩
    unfold pulse at hD
    linear_combination hD
  obtain ⟨D,hD⟩ := hz
  have h₀ : Q∣2*E*(2*(pack 3 P).coeff 2-pderiv 1 Q) := by
    · have h₁ := congrArg (fun U : Form k => (pack 3 U).coeff 1) hD
      simp only [map_mul,map_sub,map_ofNat,pack_free hE,pack_free hq,pack_velocity,axis_derivative Q hq] at h₁
      rw [←map_ofNat (Polynomial.C : Form k →+* _) 2,←map_mul,
        Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_derivative,
        Polynomial.coeff_add,Polynomial.coeff_C,if_neg Dp,zero_add,Polynomial.coeff_X_mul,
        Polynomial.coeff_C_zero] at h₁
      exact ⟨(pack 3 D).coeff 1,by linear_combination h₁⟩
  exact h₀

end
section
open Polynomial FormalFlow
open MvPolynomial (degreeOf pderiv)
variable {k : Type} [Field k] {P Q E A B b c : Form k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private theorem coeff_product {f g : Polynomial (Form k)} {df dg d : ℕ}
    (hf : f.natDegree≤df) (hg : g.natDegree≤dg) (he : d=df+dg) :
    (f*g).coeff d=f.coeff df*g.coeff dg := by
  rw [he,coeff_mul_add_eq_of_natDegree_le hf hg]

theorem low_side (hp : degreeOf 2 P≤2) :
    (pack 3 (Rank.side P)).coeff 3=pderiv 1 ((pack 3 P).coeff 2) := by
  have hx : pack 3 (MvPolynomial.X 2 : Form k)=Polynomial.X := by simp [pack]
  rw [Rank.side,map_add,map_mul,hx,coeff_add,coeff_X_mul,pack_horizontal P 0 (Or.inl rfl),
    pack_horizontal P 1 (Or.inr rfl),coeff_eq_zero_of_natDegree_lt ((pack_bound P).trans_lt
      (hp.trans_lt (by decide : 2<3))),map_zero,zero_add]

theorem pulse_top (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) :
    (pack 3 (pulse P Q)).coeff 3 =
    Q*pderiv 1 ((pack 3 P).coeff 2)+2*((pack 3 P).coeff 2)^2-(pack 3 P).coeff 2*pderiv 1 Q := by
  have hP := (pack_bound P).trans hp
  have h₁ : (pack 3 (Rank.side Q)).natDegree≤1 := by
    rw [axis_derivative Q hq]
    exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))
  have h₂ : (pack 3 P).derivative.natDegree≤1 := by
    exact (natDegree_derivative_le ..).trans (by omega)
  have h₃ : (pack 3 (Rank.side Q)).coeff 1=pderiv 1 Q := by
    rw [axis_derivative Q hq,coeff_add,coeff_C,if_neg Dp,zero_add,coeff_X_mul,coeff_C_zero]
  rw [pulse,map_sub,map_add,map_mul,map_mul,map_mul,pack_free hq,pack_velocity,
    coeff_sub,coeff_add,coeff_C_mul,low_side hp,
    coeff_product hP h₁ (d:=3) rfl,coeff_product hP h₂ (d:=3) rfl,
    h₃,coeff_derivative]
  norm_num
  ring

theorem crown_equation [CharP k 2130706433]
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hE : degreeOf 2 E=0)
    (hA : degreeOf 2 A≤1) (hB : degreeOf 2 B≤3)
    (hb : degreeOf 2 b≤4) (hc : degreeOf 2 c≤6)
    (h : (2*E*pulse P Q+A*P*Q+B*Q^2)^2=Q^3*(b*P+c*Q)) :
    (crown E ((pack 3 A).coeff 1) ((pack 3 B).coeff 3) ((pack 3 P).coeff 2) Q)^2 =
      Q^3*((pack 3 b).coeff 4*(pack 3 P).coeff 2+(pack 3 c).coeff 6*Q) := by
  have h₁ := (pack_bound A).trans hA
  have h₂ := (pack_bound P).trans hp
  have h₄ := (pack_bound b).trans hb
  let U := 2*E*pulse P Q+A*P*Q+B*Q^2
  have h₃ : (pack 3 U).natDegree≤3 := by
    apply (pack_bound _).trans
    have he : degreeOf 2 (2*E) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (MvPolynomial.degreeOf_mul_le ..).trans
      rw [←map_ofNat MvPolynomial.C 2,MvPolynomial.degreeOf_C,hE]
    refine (MvPolynomial.degreeOf_add_le ..).trans (max_le
      ((MvPolynomial.degreeOf_add_le ..).trans (max_le
      ((MvPolynomial.degreeOf_mul_le ..).trans ?_) ((MvPolynomial.degreeOf_mul_le ..).trans ?_)))
      ((MvPolynomial.degreeOf_mul_le ..).trans ?_))
    · rw [he,zero_add];exact width_pulse hp hq
    · have := MvPolynomial.degreeOf_mul_le 2 A P;omega
    have := MvPolynomial.degreeOf_pow_le 2 Q 2;omega
  have ht : (pack 3 U).coeff 3 = crown E ((pack 3 A).coeff 1) ((pack 3 B).coeff 3)
      ((pack 3 P).coeff 2) Q := by
    unfold U crown
    rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow,
      pack_free hq,pack_free hE,map_ofNat (pack 3) 2,←map_ofNat (C : Form k →+* _) 2,
      ←map_mul,←map_pow,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_C_mul,
      pulse_top hp hq,coeff_product h₁ h₂ (d:=3) rfl]
  have hh := congrArg (pack 3) h
  change pack 3 (U^2)=_ at hh
  rw [map_pow] at hh
  conv_rhs at hh => rw [map_mul,map_pow,map_add,map_mul,map_mul,pack_free hq,←map_pow]
  have hv := congrArg (fun Z₀ : Polynomial (Form k) => Z₀.coeff 6) hh
  change ((pack 3 U)^2).coeff (2*3)=_ at hv
  rw [coeff_pow_of_natDegree_le h₃,ht,coeff_C_mul,coeff_add,coeff_mul_C,
    coeff_product h₄ h₂ (d:=6) rfl] at hv
  exact hv

end
section
open FormalFlow MvPolynomial
variable {k : Type} [Field k] {H : MvPolynomial (Fin 4) (Polynomial k)}
variable {P Q E A B b c : Form k}
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
def Quiet (P Q : Form k) :=
  ∃ a q : Form k, degreeOf 3 a=0 ∧ degreeOf 3 q=0 ∧ degreeOf 2 a=0 ∧ degreeOf 2 q=0 ∧ q≠0 ∧
    (pack 3 P).coeff 2*q=Q*a

theorem quiet_top {F : Form k} (h : degreeOf 3 F=0) (n : ℕ) :
    degreeOf 3 ((pack 3 F).coeff n)=0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [h,ite_true,ite_false,decide_false,show (3:Fin 4)≠1 from by decide,zero_add]
    using Across.packaged 3 3 Dp (F:=F) le_rfl le_rfl n

variable [CharP k 2130706433]

theorem quiet_reduced (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0)
    (hz : degreeOf 3 Q<2130706433) (hn : Q≠0) (hr : IsRelPrime P Q)
    (hE : degreeOf 2 E=0) (he : E≠0) (hA : degreeOf 2 A≤1) (hB : degreeOf 2 B≤3)
    (hb : degreeOf 2 b≤4) (hc : degreeOf 2 c≤6) (hn' : b≠0)
    (he' : degreeOf 3 E=0) (hA' : degreeOf 3 A=0) (hB' : degreeOf 3 B=0)
    (hb' : degreeOf 3 b=0) (hc' : degreeOf 3 c=0)
    (h : (2*E*pulse P Q+A*P*Q+B*Q^2)^2=Q^3*(b*P+c*Q)) : Quiet P Q := by
  have hs := crown_equation hp hq hE hA hB hb hc h
  have hd := pulse_factor hq hr hE h
  let N := (pack 3 P).coeff 2
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨a,q,ha,hq',hG⟩ := extract_gcd N Q
  let G := gcd N Q
  change (pack 3 P).coeff 2=G*a at ha
  change Q=G*q at hq'
  have hrel : IsRelPrime a q := gcd_isUnit_iff_isRelPrime.mp hG
  have hgn : G≠0 := left_ne_zero_of_mul (hq' ▸ hn)
  have hqn : q≠0 := right_ne_zero_of_mul (hq' ▸ hn)
  rw [ha,hq'] at hs hd
  have h' : (2*E*pulse P Q+A*P*Q+B*Q^2)^2=(G*q)^3*(b*P+c*(G*q)) := by rw [←hq'];exact h
  have hq₀ := low_denominator hqn hrel (show IsRelPrime P (G*q) from hq' ▸ hr)
    hgn (hq' ▸ hz) he' he hb' hn' h' hs hd
  have hq₂ : degreeOf 2 q=0 := by rw [hq',degreeOf_mul_eq hgn hqn] at hq;omega
  have ha₂ : degreeOf 2 a=0 := by
    by_cases h₀ : a=0
    · simp [h₀]
    have hf := Across.packaged 3 2 Dp (F:=P) le_rfl le_rfl 2
    simp [ha,degreeOf_mul_eq hgn h₀] at hf
    omega
  refine ⟨a,q,?_,hq₀,ha₂,hq₂,hqn,by rw [ha,hq'];ring⟩
  apply low_numerator hqn hq₀ he' he (quiet_top hA' 1) (quiet_top hB' 3)
    (quiet_top hb' 4) (quiet_top hc' 6)
  rw [crown_cancel] at hs
  apply mul_left_cancel₀ (pow_ne_zero 4 hgn)
  linear_combination hs

private theorem width_disc (hw : weightedTotalDegree Fin.val H≤6) :
    degreeOf 2 (discLin H)≤4 ∧ degreeOf 2 (discConst H)≤6 ∧
    degreeOf 3 (discLin H)=0 ∧ degreeOf 3 (discConst H)=0 := by
  have hE := low_bound hw (by decide : 6≤0+2*0+3*2)
  have hA := low_bound hw (by decide : 6≤1+2*1+3*1)
  have hB := low_bound hw (by decide : 6≤3+2*0+3*1)
  have hC := low_bound hw (by decide : 6≤4+2*1+3*0)
  have hD := low_bound hw (by decide : 6≤6+2*0+3*0)
  have h₂ (i : Fin 4) : degreeOf i (2:Form k)=0 := by rw [←map_ofNat C 2,degreeOf_C]
  have h₄ (i : Fin 4) : degreeOf i (4:Form k)=0 := by rw [←map_ofNat C 4,degreeOf_C]
  have ht (i j : Fin 4) : degreeOf i (discLin H)≤(degreeOf i (part H 1 1)+degreeOf i (part H 0 1)) ⊔
      (degreeOf i (part H 0 2)+degreeOf i (part H 1 0)) ∧
      degreeOf j (discConst H)≤(2*degreeOf j (part H 0 1)) ⊔
      (degreeOf j (part H 0 2)+degreeOf j (part H 0 0)) := by
    constructor
    · apply (degreeOf_sub_le ..).trans
      apply max_le_max <;> apply (degreeOf_mul_le ..).trans <;>
        apply Nat.add_le_add_right <;> apply (degreeOf_mul_le ..).trans <;> simp only [h₂,h₄,zero_add,le_rfl]
    apply (degreeOf_sub_le ..).trans
    refine max_le_max (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans ?_)
    apply Nat.add_le_add_right
    exact (degreeOf_mul_le ..).trans (by rw [h₄,zero_add])
  obtain ⟨ha,hb⟩ := ht 2 2
  obtain ⟨hc,hd⟩ := ht 3 3
  simp only [part_free,mul_zero,add_zero,sup_idem] at hc hd
  exact ⟨ha.trans (max_le (by omega) (by omega)),hb.trans (max_le (by omega) (by omega)),
    Nat.eq_zero_of_le_zero hc,Nat.eq_zero_of_le_zero hd⟩

theorem quiet_core (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤6)
    (hh : degreeOf 3 H=2) (he : part H 2 1=0) (hc : part H 3 0=0)
    (ha : discQuad H=0) (hb : discLin H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hz : degreeOf 3 Q<2130706433)
    (hQ : Q≠0) (hr : IsRelPrime P Q) : Quiet P Q := by
  have hw' : weightedTotalDegree Fin.val H≤7 := by omega
  obtain ⟨hd₁,hd₂,hd₃,hd₄⟩ := width_disc hw
  apply quiet_reduced hp hq hz hQ hr (Nat.eq_zero_of_le_zero (low_bound hw Dp))
    (part_ne hw' hh) (low_bound (i:=1) (j:=1) hw Dp) (low_bound (i:=0) (j:=1) hw Dp)
    hd₁ hd₂ hb (part_free ..) (part_free ..) (part_free ..) hd₃ hd₄
  have ht := cleared_cubic_disc h hw' he hq hQ
  rw [echo,he,zero_mul,add_zero,discLead,hc,mul_zero,zero_mul,zero_add,ha,zero_mul,zero_add] at ht
  linear_combination ht

theorem quiet (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤6)
    (hh : degreeOf 3 H=2) (he : part H 2 1=0) (hc : part H 3 0=0)
    (ha : discQuad H=0) (hb : discLin H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hz : degreeOf 3 Q<2130706433)
    (hQ : Q≠0) : Quiet P Q := by
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hU,hV,hG⟩ := extract_gcd P Q
  let G := gcd P Q
  change P=G*U at hU
  change Q=G*V at hV
  have hrel : IsRelPrime U V := gcd_isUnit_iff_isRelPrime.mp hG
  have hgn : G≠0 := left_ne_zero_of_mul (hV ▸ hQ)
  have hvn : V≠0 := right_ne_zero_of_mul (hV ▸ hQ)
  rw [hV,degreeOf_mul_eq hgn hvn] at hq hz
  have hp' : degreeOf 2 U≤2 := by
    by_cases hu : U=0
    · simp [hu]
    rw [hU,degreeOf_mul_eq hgn hu] at hp;omega
  have h' : FormalFlow U V H := cancel_common G _ _ (by rw [←hU,←hV];exact h)
  obtain ⟨a,q,hd,hd',hv,hw₀,hn,ht⟩ := quiet_core h' hw hh he hc ha hb hp' (by omega) (by omega) hvn hrel
  refine ⟨a,q,hd,hd',hv,hw₀,hn,?_⟩
  rw [hU,hV,map_mul,pack_free (show degreeOf 2 G=0 by omega),Polynomial.coeff_C_mul,mul_assoc,ht,mul_assoc]

end
section
open Polynomial FormalFlow
section
open MvPolynomial (degreeOf pderiv)
variable {k K : Type} [Field k] [Field K] {P Q R S : Form k}
variable {m : Form k →+* K} {i : Fin 4} {V : K[X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private def relab (i : Fin 4) : Form k →+* Form k :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X i]

private theorem relab_fixed (i : Fin 4) (h : degreeOf 3 P=0) : relab i P=P := by
  change relab i P=RingHom.id _ P
  refine MvPolynomial.hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext a;simp [relab]
  fin_cases j
  · simp [relab]
  · simp [relab]
  · simp [relab]
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj h).elim

private theorem column_relabel (m : Form k →+* K) (i : Fin 4) (F : Form k) :
    column i m F=(pack 3 F).map (m.comp (relab i)) := by
  suffices column i m=(mapRingHom (m.comp (relab i))).comp (pack 3) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a;simp [column,pack,relab]
  intro j;fin_cases j <;>simp [column,pack,relab]

theorem Quiet.measure (h : Quiet P Q) (hi : Function.Injective m) (hq : degreeOf 2 Q=0)
    (hn : column i m Q≠0) (hs : column i m P=column i m Q*V) :
    ∃ a q : Form k, degreeOf 3 a=0 ∧ degreeOf 3 q=0 ∧ degreeOf 2 a=0 ∧ degreeOf 2 q=0 ∧
    m q≠0 ∧ V.coeff 2*m q=m a := by
  obtain ⟨a,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨a,q,h₁,h₂,h₃,h₄,(map_ne_zero_iff _ hi).mpr h₅,?_⟩
  rw [column_relabel,pack_free hq,map_C] at hn
  rw [column_relabel,column_relabel,pack_free hq,map_C] at hs
  have ht := congrArg (m.comp (relab i)) h₆
  rw [map_mul,map_mul,←coeff_map,hs,coeff_C_mul,RingHom.comp_apply _ _ q,
    RingHom.comp_apply _ _ a,relab_fixed i h₁,relab_fixed i h₂,mul_assoc] at ht
  exact mul_left_cancel₀ (C_ne_zero.mp hn) ht

theorem Quiet.diff {d : Derivation ℤ K K}
    (h : Quiet P Q) (hi : Function.Injective m) (hd : ∀ F : Form k, d (m F)=m (pderiv 2 F))
    (hq : degreeOf 2 Q=0) (hn : column i m Q≠0)
    (hs : column i m P=column i m Q*V) (hv : V.natDegree≤2) :
    (dc d V).natDegree≤1 := by
  obtain ⟨a,q,_,_,ha,hq',hq₀,ht⟩ := h.measure hi hq hn hs
  have hz {F : Form k} (hf : degreeOf 2 F=0) : d (m F)=0 := by
    have hh := dc_right hd F
    change dc d ((pack 3 F).map m)=0 at hh
    rw [pack_free hf,map_C,dc_C,C_eq_zero] at hh
    exact hh
  have h₂ := congrArg d ht
  rw [Derivation.leibniz,hz ha,hz hq',smul_zero,zero_add,smul_eq_mul] at h₂
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn'
  rw [dc_coeff]
  by_cases he : n=2
  · rw [he];exact (mul_eq_zero.mp h₂).resolve_left hq₀
  rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

theorem no_quiet_secant [CharP K 2130706433]
    {d : Derivation ℤ K K} {b W U T M : K[X]} {r s : K}
    (h : Secant d 0 b V W U T M r s) (hb : b≠0)
    (hW : dc d W=0) (hT : dc d T=0) (hl : (dc d V).natDegree≤1)
    (hf : (V-W).natDegree=2) : False := by
  have hm : M≠0 := by
    intro e
    have hh := h.right
    rw [e,zero_mul,zero_mul,zero_add] at hh
    exact hb hh.symm
  have hu : U.natDegree≤M.natDegree+1 := by
    rw [←drop_n (F:=U) h.nonzero,h.ordinate,natDegree_neg]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add_left hl _)
  have hd := congrArg (dc d) h.left
  simp only [map_sub,hW,hT,sub_zero,Derivation.leibniz,smul_eq_mul,h.scales] at hd
  have h₁ : C s*(M*(V-W))=dc d U-M*dc d V := by linear_combination -hd
  have hfn : V-W≠0 := by intro e;rw [e,natDegree_zero] at hf;omega
  have h₂ : (C s*(M*(V-W))).natDegree≤M.natDegree+1 := by
    rw [h₁]
    exact (natDegree_sub_le ..).trans (max_le ((dc_width ..).trans hu)
      ((natDegree_mul_le ..).trans (Nat.add_le_add_left hl _)))
  rw [drop_n h.moves,natDegree_mul hm hfn,hf] at h₂
  omega

end
section
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K L : Type} [Field k] [Field K] [Field L]
variable {P Q R S : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 1650000
set_option maxRecDepth 15000
theorem no_low [CharP K 2130706433] {V W J L₁ U T : K[X]}
    (hw : weightedTotalDegree Fin.val H≤7) (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hS : S≠0)
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (ha₀ : discQuad H=0) (hb : discLin H≠0) (hqt : Quiet P Q)
    (p : Side μ 2 P Q H V J U) (q : Side μ 3 R S H W L₁ T)
    (hf : (V-W).natDegree=2) (hcop : IsCoprime (V-W) (U+T)) : False := by
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hi₃ := column_injective hi
  have hi₂ := left_injective hi
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ hi₂).mpr hQ
  have hs' : π₃ S≠0 := (map_ne_zero_iff _ hi₃).mpr hS
  have hb' := (map_ne_zero_iff _ hi₃).mpr hb
  have hd' : π₃ (discLin H)^2-4*π₃ (discQuad H)*π₃ (discConst H)≠0 := by
    rw [ha₀,map_zero,mul_zero,zero_mul,sub_zero]
    exact pow_ne_zero 2 hb'
  obtain ⟨d,hd⟩ := diff_extend (k:=k) (K:=K)
  obtain ⟨hv,ht⟩ := q.right_const hd hs'
  have hl := diff_live hi hd hpq h₁ h₂ p.slope
  have hfn : V-W≠0 := fun hz => by rw [hz,natDegree_zero] at hf;omega
  obtain ⟨ha,hcap⟩ := disc_cap μ hw
  obtain ⟨M,r,s,hsec⟩ := secant_exists (dc_right hd (discQuad H)) (dc_right hd (discLin H))
    (dc_right hd (discConst H)) hl hv ht ha hd' hcap p.conic q.conic hfn hcop
  rw [ha₀,map_zero] at hsec
  exact no_quiet_secant hsec hb' hv ht (hqt.diff hi hd hq hq' p.slope p.width) hf

open Arrow Vertical

theorem low_strong_cut (h : FormalFlow P Q H)
    (hw : weightedTotalDegree Fin.val H≤7) (ha₀ : discQuad H=0) (hb : discLin H≠0)
    (hqt : Quiet P Q) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    StrongCut (physicalF σ P Q) (physicalG σ P Q H) := by
  intro L _ m hi x hn hf hg
  let K := FractionRing (Form k)
  let ν := algebraMap (Form k) K
  have hin : Function.Injective ν := IsFractionRing.injective ..
  letI : CharP K 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (ν.comp MvPolynomial.C) from hin.comp (MvPolynomial.C_injective _ _)) _
  let ψ : K →+* L := IsFractionRing.lift hi
  have hm : ψ.comp ν=m := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hi a)
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ ha
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  obtain ⟨V,J,U,p⟩ := solve ν 2 h hw he hc hp hq ((map_ne_zero_iff _ (left_injective hin)).mpr hQ)
  obtain ⟨W,L₁,T,q⟩ := solve ν 3 h' hw he hc hr hs ((map_ne_zero_iff _ (column_injective hin)).mpr hS)
  obtain ⟨hF,hG⟩ := link p q ψ hm
  change (physicalF σ P Q).map m=_ at hF
  change (physicalG σ P Q H).map m=_ at hG
  rw [hF] at hn hf ⊢
  rw [hG] at hg ⊢
  apply force_cut ψ ((natDegree_sub_le ..).trans (max_le p.width q.width)) _ hn hf hg
  intro htwo hcop
  exact no_low hw hQ hq hS hpq h₁ h₂ ha₀ hb hqt p q htwo hcop

end
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option Elab.async false
section
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
variable {dx dy ds dt : Derivation ℤ K K} {w k : K} {A B V W U T F «Y» r : K[X]}
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
structure Vertex (dx dy : Derivation ℤ K K) (V W A B r : K[X]) (w m : K) : Prop where
  slope : r.coeff 1≠0
  root : r=C (r.coeff 1)*(«X»-C m)
  live : dy w≠0
  invariant : dx w+m*dy w=0
  left : A=C (A.coeff 2)*(«X»-C m)^2+C (A.eval m)
  right : B=C (B.coeff 2)*(«X»-C m)^2+C (B.eval m)
  difference : C w*(V-W)=(C w-1)*(C (w*A.coeff 2-B.coeff 2)*(«X»-C m)^2-
    C (B.eval m-w*A.eval m))

omit [CharP K 2130706433] in
private theorem centered {m : K} (hF : F.natDegree≤2)
    (hc : F.coeff 1+2*F.coeff 2*m=0) :
    F=C (F.coeff 2)*(«X»-C m)^2+C (F.eval m) := by
  have h : F=C (F.coeff 2)*«X»^2+C (F.coeff 1)*«X»+C (F.coeff 0) := by
    have hh := as_sum_range_C_mul_X_pow' F (show F.natDegree<3 by omega)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at hh
    exact hh.trans (by ring)
  have he := congrArg (eval m) h
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C] at he
  refine h.trans ?_
  rw [he]
  have hk := congrArg (C : K →+* K[X]) hc
  simp only [map_add,map_mul,map_ofNat,map_zero,map_pow] at hk ⊢
  linear_combination («X»-C m)*hk

theorem vertex (p : Basis V W U T «Y» A B w)
    (hF : (V-W).natDegree=2) (ha : A.natDegree≤2) (hb : B.natDegree≤2)
    (hr : r.natDegree≤1) (hn : r≠0)
    (x : Axis dx ds dt w k (A.coeff 1) (B.coeff 1) (r.coeff 0))
    (y : Axis dy ds dt w k (2*A.coeff 2) (2*B.coeff 2) (r.coeff 1))
    (hxy : Comm dx dy) (hk : k≠0) (hs : ds w≠0) (ht : dt w= -k*w) :
    ∃ m : K, Vertex dx dy V W A B r w m := by
  obtain ⟨hp,hq⟩ := parallel x y hxy p.nonzero hk hs ht
  have h₁ : r.coeff 1≠0 := by
    intro h
    have h₀ : r.coeff 0≠0 := fun e => hn (by
      refine (eq_X_add_C_of_natDegree_le_one hr).trans ?_;simp [e,h])
    rw [h,mul_zero] at hp hq
    have hA := (mul_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_right h₀)).resolve_left two_ne
    have hB := (mul_eq_zero.mp ((mul_eq_zero.mp hq.symm).resolve_right h₀)).resolve_left two_ne
    have hf : (V-W).coeff 2≠0 := by
      rw [←hF]
      exact leadingCoeff_ne_zero.mpr (by intro hz;simp [hz] at hF)
    apply hf
    rw [p.left,p.right]
    simp [coeff_sub,coeff_add,coeff_mul_C,hA,hB]
  let m := -r.coeff 0/r.coeff 1
  have hm : m*r.coeff 1= -r.coeff 0 := div_mul_cancel₀ _ h₁
  have hA : A.coeff 1+2*A.coeff 2*m=0 := by
    apply mul_right_cancel₀ h₁
    linear_combination hp+2*A.coeff 2*hm
  have hB : B.coeff 1+2*B.coeff 2*m=0 := by
    apply mul_right_cancel₀ h₁
    linear_combination hq+2*B.coeff 2*hm
  have ha' := centered ha hA
  have hb' := centered hb hB
  refine ⟨m,h₁,?_,y.live hs h₁,?_,ha',hb',?_⟩
  · refine (eq_X_add_C_of_natDegree_le_one hr).trans ?_
    have hh := congrArg (C : K →+* K[X]) hm
    rw [map_mul,map_neg] at hh
    linear_combination hh
  · linear_combination x.equation+m*y.equation+(-w^2+w)*hA+(1-w)*hB+2*w*hm
  · have hi : C w*C w⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ p.nonzero,map_one]
    rw [p.left,p.right]
    simp only [map_sub,map_mul]
    linear_combination B*hi+C w*(C w-1)*ha'+(1-C w)*hb'

end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial
variable {K L : Type} [Field K] [Field L]
variable {x : K}
set_option maxHeartbeats 1700000
private theorem root_comm {a : L} (d e : Derivation ℤ L L)
    (ha : 2*a≠0) (h : d (e (a^2))=e (d (a^2))) : d (e a)=e (d a) := by
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add] at h
  apply mul_left_cancel₀ ha
  linear_combination h

private theorem mul_commute (d e : Derivation ℤ L L) (a b : L)
    (ha : d (e a)=e (d a)) (hb : d (e b)=e (d b)) : d (e (a*b))=e (d (a*b)) := by
  simp only [Derivation.leibniz,smul_eq_mul,map_add,ha,hb]
  ring

local notation "P" => («X»^2-C x)

private theorem extend_one [CharP K 2130706433] (hx : x≠0) [Fact (Irreducible P)]
    (d : Derivation ℤ K K) :
    ∃ D : Derivation ℤ (AdjoinRoot P) (AdjoinRoot P),
      ∀ u : K, D (AdjoinRoot.of P u)=AdjoinRoot.of P (d u) := by
  let : Differential K := ⟨d⟩
  let t := d x/(2*x)
  let D := Differential.implicitDeriv (C t*«X»)
  have ht : 2*t*x=d x := by
    linear_combination div_mul_cancel₀ (d x) (mul_ne_zero two_ne hx)
  have hD : D P=C (2*t)*P := by
    unfold D
    rw [map_sub,pow_two,Derivation.leibniz,smul_eq_mul,
      Differential.implicitDeriv_C,Differential.implicitDeriv_X]
    change «X»*(C t*«X»)+«X»*(C t*«X»)-C (d x)=_
    rw [←ht,map_mul,map_mul,map_ofNat];ring
  have hh : ∀ u, (AdjoinRoot.mk P).toIntAlgHom u=0 →
      (AdjoinRoot.mk P).toIntAlgHom (D u)=0 := by
    simp only [RingHom.toIntAlgHom_apply,AdjoinRoot.mk_eq_zero]
    rintro u ⟨v,rfl⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hD]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  refine ⟨Derivation.liftOfSurjective (f:=(AdjoinRoot.mk P).toIntAlgHom)
    AdjoinRoot.mk_surjective (d:=D) hh,?_⟩
  intro u
  change Derivation.liftOfSurjective _ _ ((AdjoinRoot.mk P).toIntAlgHom (C u))=_
  rw [Derivation.liftOfSurjective_apply]
  unfold D
  rw [Differential.implicitDeriv_C]
  rfl

theorem quadratic_field [CharP K 2130706433] (hx : x≠0) :
    ∃ (M : Type) (_ : Field M) (ι : K →+* M) (u : M)
      (lift : Derivation ℤ K K → Derivation ℤ M M),
      u^2=ι x ∧ (∀ d y, lift d (ι y)=ι (d y)) ∧
      ∀ d e, Comm d e → Comm (lift d) (lift e) := by
  by_cases hs : ∃ u : K,u^2=x
  · obtain ⟨u,hu⟩ := hs
    exact ⟨K,inferInstance,RingHom.id K,u,id,hu,fun _ _ => rfl,fun _ _ h => h⟩
  have : Fact (Irreducible P) := ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun u hh => hs ⟨u,hh⟩)⟩
  let ι := AdjoinRoot.of P
  have : CharP (AdjoinRoot P) 2130706433 := charP_of_injective_ringHom ι.injective _
  choose lift hlift using extend_one hx
  refine ⟨AdjoinRoot P,inferInstance,ι,AdjoinRoot.root P,lift,
    root_X_pow_sub_C_pow 2 x,hlift,?_⟩
  intro d e h
  have hc (a : K) : lift d (lift e (ι a))=lift e (lift d (ι a)) := by
    simp only [ι,hlift,h a]
  have hr : lift d (lift e (AdjoinRoot.root P))=lift e (lift d (AdjoinRoot.root P)) := by
    apply root_comm _ _ (mul_ne_zero two_ne (root_X_pow_sub_C_ne_zero Dp x))
    rw [root_X_pow_sub_C_pow]
    exact hc x
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  induction p using Polynomial.induction_on with
  | C a => exact hc a
  | add A B ha hb => simp only [map_add,ha,hb]
  | monomial n a h =>
    rw [pow_succ «X» n,←mul_assoc,map_mul]
    exact mul_commute _ _ _ _ h hr

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {P Q R S : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable {i j : Fin 4} {m : Form k →+* K}
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500
theorem echo_size (σ : k →+* k)
    (ha : Associated H (MvPolynomial.map (mapRingHom σ) H)) :
    (pack 2 (echo H P Q)).natDegree=
      (pack 3 (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q))).natDegree := by
  let p := Equiv.swap (2:Fin 4) 3
  let g : Form k →+* Form k := (MvPolynomial.map σ).comp (MvPolynomial.rename p).toRingHom
  have hi : Function.Injective g := (MvPolynomial.map_injective σ σ.injective).comp
    (MvPolynomial.rename_injective _ p.injective)
  have h (F : Form k) : (pack 2 F).map g=pack 3 (MvPolynomial.map σ F) := by
    suffices (mapRingHom g).comp (pack 2)=(pack 3).comp (MvPolynomial.map σ) from
      DFunLike.congr_fun this F
    apply MvPolynomial.ringHom_ext
    · intro a;simp [g,pack]
    intro i;fin_cases i <;> simp [g,p,pack,Equiv.swap_apply_def]
  obtain ⟨δ,hδ,hh⟩ := associated_parts σ ha
  have hk : pack 3 (c₀ δ)=C (c₀ δ) := by simp [pack]
  rw [←natDegree_map_eq_of_injective hi,h,echo_conjugate σ δ hh,map_mul,hk,
    natDegree_C_mul ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hδ)]

theorem Side.echo_size {V J U : K[X]} (p : Side m i P Q H V J U)
    (hm : Function.Injective m) (hq : degreeOf 2 Q=0) (hn : column i m Q≠0) :
    U.natDegree=(pack i (echo H P Q)).natDegree := by
  have hw := Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hq)
  have hf := eq_C_of_natDegree_eq_zero hw
  have ht : (column i m Q).coeff 0≠0 := C_ne_zero.mp (hf ▸ hn)
  rw [←column_width hm,p.value,hf,←map_pow,natDegree_C_mul (pow_ne_zero _ ht)]

theorem Quiet.static (h : Quiet P Q) (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j≠i)
    (hq : degreeOf 2 Q=0) (hn : column i (retrace m i) Q≠0)
    {V : Polynomial (RatFunc K)} (hs : column i (retrace m i) P=column i (retrace m i) Q*V) :
    ∃ z : K, V.coeff 2=cc z := by
  obtain ⟨a,q,ha,hq',ha₂,hq₂,h₀,ht⟩ := h.measure (retrace_injective hm i) hq hn hs
  have fixed {D : Form k} (hd : degreeOf 3 D=0) (hd' : degreeOf 2 D=0) :
      retrace m i D=cc (m D) := by
    have he := mapped_side m hi hj D
    rw [column_free j _ hd,column_free j _ hd] at he
    change (pack 3 D).map (retrace m i)=((pack 3 D).map m).map cc at he
    rw [pack_free hd',map_C,map_C,map_C] at he
    exact C_injective he
  rw [fixed hq' hq₂] at h₀ ht
  rw [fixed ha ha₂] at ht
  exact ⟨m a/m q,by rw [map_div₀,eq_div_iff h₀];exact ht⟩

end
section
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {U D G F V : Polynomial (RatFunc K)} {T W b c : K[X]} {x : RatFunc K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500
private theorem leading_static {n : ℕ} (h : F.natDegree≤n) (hz : ∃ z : K, F.leadingCoeff=cc z) :
    ∃ z : K, F.coeff n=cc z := by
  rcases h.eq_or_lt with rfl|hl
  · exact hz
  exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt hl,map_zero]⟩

private theorem of_square {u : RatFunc K} {c : K} (he : u^2=cc c) : ∃ z : K,u=cc z := by
  by_contra hf
  apply RatFunc.transcendental_of_ne_C u hf
  apply IsAlgebraic.of_pow (by decide : 0<2)
  rw [he,←RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

private theorem leading_pin (hn : U≠0) (ht : U.natDegree=T.natDegree) (hg : U+μ T≠0)
    (hz : ∃ z : K, ((U-μ T)*(U+μ T)).leadingCoeff=cc z) :
    Pinned U T := by
  let n := U.natDegree
  have ht' : (μ T).natDegree=n := by rw [coe_mapRingHom,natDegree_map_eq_of_injective (cc).injective];exact ht.symm
  have hu : U.coeff n≠0 := leadingCoeff_ne_zero.mpr hn
  have h₀ : U.natDegree≤n := le_rfl
  have h₁ : (U^2-(μ T)^2).natDegree≤2*n := by
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow,natDegree_pow,ht',max_self]
  have hz' := hz
  rw [mul_comm (U-μ T),←sq_sub_sq] at hz'
  obtain ⟨a,ha⟩ := leading_static h₁ hz'
  rw [coeff_sub,coeff_pow_of_natDegree_le h₀,coeff_pow_of_natDegree_le ht'.le,coe_mapRingHom,coeff_map] at ha
  obtain ⟨u,hu'⟩ := of_square (c:=a+(T.coeff n)^2)
    (u:=U.coeff n) (by rw [map_add,map_pow];exact sub_eq_iff_eq_add.mp ha)
  refine ⟨measured_coeff hu' hu,?_⟩
  have he : (U+μ T).coeff n=cc (u+T.coeff n) := by rw [coeff_add,hu',coe_mapRingHom,coeff_map,map_add]
  by_cases ht₀ : (U+μ T).coeff n=0
  case neg => exact measured_coeff he ht₀
  have hd : (U-μ T).coeff n≠0 := by
    intro h
    apply hu
    rw [coeff_add] at ht₀
    rw [coeff_sub,sub_eq_zero] at h
    rw [←h,←two_mul,←map_ofNat cc 2] at ht₀
    exact (mul_eq_zero.mp ht₀).resolve_left ((map_ne_zero_iff _ (cc).injective).mpr two_ne)
  have hd' : (U-μ T).natDegree=n := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le ..).trans (max_le h₀ ht'.le)) hd
  have hd₀ : (U-μ T).leadingCoeff=cc (u-T.coeff n) := by
    rw [←coeff_natDegree,hd',coeff_sub,hu',coe_mapRingHom,coeff_map,map_sub]
  have hn' : cc (u-T.coeff n)≠0 := by rw [←hd₀,←coeff_natDegree,hd'];exact hd
  obtain ⟨r,hr⟩ := hz
  rw [leadingCoeff_mul,hd₀] at hr
  refine measured_coeff (n:=(U+μ T).natDegree) (z:=r/(u-T.coeff n)) ?_ (leadingCoeff_ne_zero.mpr hg)
  rw [coeff_natDegree,map_div₀,eq_div_iff hn',mul_comm,hr]

theorem low_pin [IsAlgClosed K] (h₁ : U^2=μ b*V+μ c) (h₂ : T^2=b*W+c)
    (ht : U.natDegree=T.natDegree) (hz : ∃ z : K,V.coeff 2=cc z)
    (hf : (V-μ W).eval x=0) (hg : (U+μ T).eval x≠0) (hx : ¬IsAlgebraic K x)
    (hn : V≠μ W) (hw : (V-μ W).natDegree≤2) :
    Pinned U T ∨ ∃ H : K[X], H≠0 ∧ V-μ W∣(Polynomial.X-C x)*μ H := by
  by_cases hF : (V-μ W).natDegree=2
  case neg =>
    right
    refine ⟨1,one_ne_zero,fixed_factor (sub_ne_zero.mpr hn) hf hx one_ne_zero ?_ ?_⟩
    · rw [map_one];exact one_dvd _
    rw [natDegree_one];omega
  left
  have heq : (U-μ T)*(U+μ T)=μ b*(V-μ W) := by
    have h₂' : (μ T)^2=μ b*μ W+μ c := by rw [←map_pow,h₂,map_add,map_mul]
    linear_combination h₁-h₂'
  have hu : U≠0 := by
    intro e
    have hv := congrArg (eval x) heq
    rw [eval_mul,eval_mul,hf,mul_zero] at hv
    have h := (mul_eq_zero.mp hv).resolve_right hg
    rw [eval_sub,e,eval_zero,zero_sub,neg_eq_zero] at h
    exact hg (by rw [eval_add,e,eval_zero,h,zero_add])
  apply leading_pin hu ht (fun e => hg (by rw [e,eval_zero]))
  obtain ⟨a,ha⟩ := hz
  refine ⟨b.leadingCoeff*(a-W.coeff 2),?_⟩
  rw [heq,leadingCoeff_mul,
    ←coeff_natDegree (p:=V-μ W),hF,coeff_sub,ha,coe_mapRingHom,leadingCoeff_map,coeff_map,map_mul,map_sub]

end
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k} {L : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [Infinite k] [CharP k 2130706433] [CharP K 2130706433] [IsAlgClosed K]
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem low_axis (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j=2 ∨ j=3) (hji : j≠i)
    (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (ha : discQuad H=0) (hb₀ : discLin H≠0) (hqt : Quiet P Q)
    (hsz : (pack i (echo H P Q)).natDegree=(pack j (echo H R S)).natDegree)
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hq : degreeOf 2 Q=0) (hs : degreeOf 2 S=0)
    (hp : degreeOf 2 P≤2) (hr' : degreeOf 2 R≤2) (hQ : Q≠0) (hS : S≠0)
    (hspace : three_space m i P Q)
    (hL : Carrier (edge i j P Q R S) (traceSum i j P Q R S H) L)
    (hf : edge i j P Q R S≠0) (hg : ¬L∣traceSum i j P Q R S H)
    (hcut : StrongCut (edge i j P Q R S) (traceSum i j P Q R S H)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let f := retrace m i
  let x := rootAt m i L
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  have hfi := retrace_injective hm i
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := test_at hm hL hf hg hcut i
  by_cases hx : IsAlgebraic K x
  · exact fixed_row hm hL.prime hL.linear hn hx
  have hnQ : column i f Q≠0 := (map_ne_zero_iff _ (injective_axis hfi hi)).mpr hQ
  have hnS : column j f S≠0 := (map_ne_zero_iff _ (injective_axis hfi hj)).mpr hS
  have hmS : column j m S≠0 := (map_ne_zero_iff _ (injective_axis hm hj)).mpr hS
  obtain ⟨V,J,U,p⟩ := solve f i h hw he hc hp hq hnQ
  obtain ⟨W,M,T,q⟩ := solve m j h' hw he hc hr' hs hmS
  obtain ⟨hF,hG⟩ := clear_axis hi hji p q
  rw [hF] at h₁ h₂ h₄
  rw [hG] at h₃ h₄
  obtain ⟨hne,hval,hgood,hdvd⟩ := unscale_cut ((unit_axis hnQ hq).mul (unit_axis hnS hs)) h₁ h₂ h₃ h₄
  obtain ⟨e₁,e₂,e₃,e₄⟩ := mapped_disc (H:=H) m hi hji
  have hb := (map_ne_zero_iff _ (column_injective hm)).mpr hb₀
  have hcon := p.conic
  unfold f at hcon
  rw [e₁,e₂,e₃,ha,map_zero,map_zero,zero_mul,zero_add] at hcon
  have ht := q.conic
  rw [ha,map_zero,zero_mul,zero_add] at ht
  have hwidth := (natDegree_sub_le ..).trans (max_le p.width (mirrored hi hji q).width)
  have hu : U.natDegree=T.natDegree := by
    rw [p.echo_size hfi hq hnQ,q.echo_size hm hs hmS,hsz]
  have hpin := low_pin hcon ht hu (hqt.static hm hi hji hq hnQ p.slope) hval hgood hx hne hwidth
  obtain ⟨D,A,B,E,F,l,hab,hl,hv,hE,hF',hE',he'⟩ := parabola hb hcon ht hdvd hval hgood hx hne
    hwidth hpin
  exact project_square hm hi hL.prime hL.linear hn hspace hq hnQ p.slope hb hab hl hv hE hF' hE' he'

end
section
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf weightedTotalDegree)
section
variable {k K : Type} [Field k] [Field K] [Infinite k] [CharP k 2130706433]
variable {P Q R S : Form k} {L F G : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {m : Form k →+* K}
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
theorem low_both [CharP K 2130706433] [IsAlgClosed K] (hm : Function.Injective m)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H=0) (hb : discLin H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hqt : Quiet P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hqt' : Quiet (MvPolynomial.map σ P) (MvPolynomial.map σ Q))
    (hspace : three_space m 2 P Q)
    (hspace' : three_space m 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q))
    (hL : Carrier (physicalF σ P Q) (physicalG σ P Q H) L)
    (hf : physicalF σ P Q≠0) (hg : ¬L∣physicalG σ P Q H)
    (hcut : StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    RowStable m 2 (pair L).1 (pair L).2 ∧ RowStable m 3 (pair L).1 (pair L).2 := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have ht := echo_size (P:=P) (Q:=Q) σ has
  constructor
  · exact low_axis hm (.inl rfl) (.inr rfl) Dp hw he hc ha hb hqt ht h h' hq hs hp hr hQ hS
      hspace hL hf hg hcut
  have hF : edge 3 2 R S P Q= -physicalF σ P Q := neg_sub .. |>.symm
  have hG : traceSum 3 2 R S P Q H=physicalG σ P Q H := add_comm ..
  apply low_axis hm (.inr rfl) (.inl rfl) Dp hw he hc ha hb hqt' ht.symm h' h hs hq hr hp hS hQ
    hspace'
  · rw [hF,hG];exact reverse_carrier hL
  · rw [hF];exact neg_ne_zero.mpr hf
  · rw [hG];exact hg
  · rw [hF,hG];exact reverse_cut hcut

end
section
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem low_data (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤6)
    (ha : discQuad H=0) (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (pz : degreeOf 3 P<2130706433) (qz : degreeOf 3 Q<2130706433)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hg : physicalG σ P Q H≠0) :
    discLin H≠0 ∧ Quiet P Q ∧ Quiet (MvPolynomial.map σ P) (MvPolynomial.map σ Q) ∧
    StrongCut (physicalF σ P Q) (physicalG σ P Q H) ∧
    OneCut σ (physicalF σ P Q) (physicalG σ P Q H) := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hw' : weightedTotalDegree Fin.val H≤7 := by omega
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hd : det H≠0 := by
    by_cases hz : echo H P Q≠0
    · exact disc_ne h hw' hh hprime he hc hQ hq hz
    by_cases hy : echo H R S≠0
    · exact disc_ne h' hw' hh hprime he hc hS hs hy
    apply False.elim
    apply hg
    change traceSum 2 3 P Q R S H=0
    simp [traceSum,not_ne_iff.mp hz,not_ne_iff.mp hy]
  have hb : discLin H≠0 := by
    intro hz
    apply hd
    rw [det,ha,hz,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2≠0)]
  have qt := quiet h hw hh he hc ha hb hp hq qz hQ
  have qt' := quiet h' hw hh he hc ha hb hr hs ((mapped_width σ 3 Q).trans_lt qz) hS
  have ht := low_strong_cut h hw' ha hb qt he hc hQ hq hp hvar pz qz σ hσ has
  refine ⟨hb,qt,qt',ht,?_⟩
  intro L _ _ _ m hi τ hτ hξ hy ht' x hn hf hg
  exact ht L m hi x hn hf hg

end
end
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
theorem low_balance (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤6) (ha : discQuad H=0)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q) (hspace : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0) :
    ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StablePair (pair L).1 (pair L).2 := by
  have hp' : degreeOf 3 P<2130706433 := by omega
  have hq' : degreeOf 3 Q<2130706433 := by omega
  have hg' : physicalG σ P Q H≠0 := by
    intro e;rw [e,Polynomial.map_zero,eval_zero] at hg;contradiction
  obtain ⟨hb,qt,qt',hcut,ht⟩ := low_data h hw ha hh hprime he hc hp hq hQ hp' hq' hvar σ hσ has hg'
  obtain ⟨L,hL⟩ := ht.light hn hf hg
  have hF : physicalF σ P Q≠0 := by intro e;rw [e,Polynomial.map_zero] at hn;contradiction
  have hG : ¬L∣physicalG σ P Q H := by
    rintro ⟨D,hD⟩
    apply hg
    rw [hD,Polynomial.map_mul,eval_mul,hL.test φ u hn hf hg,zero_mul]
  let E := FractionRing (Form k)
  let K := AlgebraicClosure E
  let m := (algebraMap E K).comp (algebraMap (Form k) E)
  have hm : Function.Injective m := (algebraMap E K).injective.comp (IsFractionRing.injective ..)
  letI : CharP K 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (m.comp MvPolynomial.C) from hm.comp (MvPolynomial.C_injective _ _)) _
  obtain ⟨h₁,h₂⟩ := low_both hm h (by omega) he hc ha hb hp hq hQ qt σ hσ has qt'
    (loom_space hspace m 2 (.inl rfl)) (loom_space_map hspace σ hσ m 3 (.inr rfl)) hL hF hG hcut
  obtain ⟨hu,hv⟩ := raw_dimensions σ py qy pz qz hL hF
  exact ⟨L,hL,two_axes_full hm hu hv h₁ h₂⟩

end
end
section
set_option maxHeartbeats 1800000
namespace Flat
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
variable {d : Derivation ℤ K K} {w : K} {A B F G L : K[X]}

private theorem moving_factor
    (hw : w≠0) (hs : d w≠0) (ha : dc d A=0) (hb : dc d B=0)
    (hF : F=A*C w^2-B) (hn : ¬ F∣A)
    (hg : dc d G=0) (hdeg : G.natDegree<2130706433) (h : F∣G) : G=0 := by
  by_contra hg'
  have he := factor_fixed hg' hdeg hg h
  have hd : dc d F=C (2*w*d w)*A := by
    rw [hF,map_sub,hb,pow_two]
    simp only [Derivation.leibniz,smul_eq_mul,dc_C,ha,map_mul,map_ofNat]
    ring
  rw [hd] at he
  exact hn ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne hw) hs))).dvd_mul_left.mp he)

theorem odd_separation
    (hw : w≠0) (hs : d w≠0) (ha : dc d A=0) (hb : dc d B=0)
    (hF : F=A*C w^2-B) (hn : ¬ F∣A)
    (hg : dc d G=0) (hl : dc d L=0)
    (h₁ : (A*G^2-B*L^2).natDegree<2130706433)
    (h₂ : (L^2).natDegree<2130706433)
    (h : F∣G+C w*L) : G=0 ∧ L=0 := by
  have h₀ : A*G^2-B*L^2=0 := by
    refine moving_factor hw hs ha hb hF hn ?_ h₁ ?_
    · simp only [pow_two,map_sub,Derivation.leibniz,smul_eq_mul,hg,hl,ha,hb]
      ring
    convert dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h (G-C w*L)) A)
      (dvd_mul_right F (L^2)) using 1
    rw [hF]
    ring
  have hL : L=0 := by
    by_contra hL
    obtain ⟨T,hT⟩ := h
    have hN : F≠0 := by
      intro hz
      have hh := congrArg (dc d) hF
      rw [hz,map_zero,map_sub,hb,pow_two] at hh
      simp only [Derivation.leibniz,smul_eq_mul,dc_C,ha] at hh
      have hh' : C (2*w*d w)*A=0 := by
        simp only [map_mul,map_ofNat]
        linear_combination -hh
      apply hn
      rw [(mul_eq_zero.mp hh').resolve_left (C_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero two_ne hw) hs))]
      exact dvd_zero _
    have hd : G-C w*L∣L^2 := by
      refine ⟨-A*T,?_⟩
      apply mul_left_cancel₀ hN
      linear_combination h₀-A*(G-C w*L)*hT+L^2*hF
    have hd' := factor_fixed (pow_ne_zero 2 hL) h₂ (d:=d)
      (by simp [pow_two,Derivation.leibniz,hl]) hd
    rw [map_sub,hg,zero_sub,Derivation.leibniz,hl,smul_zero,zero_add,smul_eq_mul,dc_C,
      dvd_neg] at hd'
    have hdiv := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)).dvd_mul_right.mp hd'
    have hdeg : L.natDegree<2130706433 := by rw [natDegree_pow] at h₂;omega
    obtain ⟨t,ht⟩ := dc_scale (fun hz => by rw [hz,zero_dvd_iff] at hdiv;exact hL hdiv)
      (show G-C w*L ∣ dc d (G-C w*L) by
        rw [map_sub,hg,zero_sub,Derivation.leibniz,hl,smul_zero,zero_add,smul_eq_mul,dc_C,dvd_neg]
        exact dvd_mul_of_dvd_left hdiv _)
    rw [map_sub,hg,zero_sub,Derivation.leibniz,hl,smul_zero,zero_add,smul_eq_mul,dc_C] at ht
    have hkill : G+C w*L≠0 := by
      intro hz
      have hbad := congrArg (dc d) hz
      rw [map_add,hg,zero_add,Derivation.leibniz,hl,smul_zero,zero_add,smul_eq_mul,dc_C,map_zero] at hbad
      exact mul_ne_zero hL (C_ne_zero.mpr hs) hbad
    have ht' : t≠0 := fun hz => neg_ne_zero.mpr (mul_ne_zero hL (C_ne_zero.mpr hs))
      (ht.trans (by rw [hz,map_zero,zero_mul]))
    have hu : C t*(G+C w*L)=C (2*t*w-d w)*L := by
      simp only [map_sub,map_mul,map_ofNat]
      linear_combination -ht
    have hv : C (2*t*w-d w)≠0 := left_ne_zero_of_mul (hu ▸ mul_ne_zero (C_ne_zero.mpr ht') hkill)
    exact hL (moving_factor hw hs ha hb hF hn hl hdeg
      ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hv))).dvd_mul_left.mp
        (hu ▸ (dvd_mul_of_dvd_right (show F∣G+C w*L from ⟨T,hT⟩) (C t)))))
  rw [hL,mul_zero,add_zero] at h
  rw [hL,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at h₀
  have ha' : A≠0 := fun hz => hn (hz.symm ▸ dvd_zero F)
  exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h₀).resolve_left ha'),hL⟩

end Flat
end
section
open Polynomial
variable {K : Type} [Field K]
variable {V W U T F : K[X]} {s m t a b c : K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
def along (dx dy : Derivation ℤ K K) (V F : K[X]) : K[X] :=
  dc dx F + «X» * dc dy F + V * F.derivative

private theorem dc_X (d : Derivation ℤ K K) : dc d «X»=0 := by
  ext n
  rw [dc_coeff,coeff_X,coeff_zero]
  split <;> simp

variable (dx dy : Derivation ℤ K K)

theorem along_dvd (h : V-W ∣ along dx dy V V - along dx dy W W) :
    V-W ∣ along dx dy V (V-W) := by
  convert dvd_sub h (dvd_mul_right (V-W) W.derivative) using 1
  simp only [along,map_sub]
  ring

private theorem along_remove (hs : s≠0) (h : C s * F ∣ along dx dy V (C s * F)) :
    F ∣ along dx dy V F := by
  apply (mul_dvd_mul_iff_left (C_ne_zero.mpr hs)).mp
  have hu := (isUnit_iff_ne_zero.mpr hs).map C
  have hh : C s*F ∣ (C (dx s)+«X»*C (dy s))*F :=
    mul_dvd_mul hu.dvd dvd_rfl
  convert dvd_sub h hh using 1
  simp only [along,Derivation.leibniz,smul_eq_mul,dc_C,derivative_mul,derivative_C]
  ring

private theorem zero_low
    (h : («X»-C m)^2-C t ∣ C a + («X»-C m)*C b) : a=0 ∧ b=0 := by
  have hw : ((«X»-C m)^2-C t).natDegree=2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow,natDegree_X_sub_C,natDegree_C];decide),
        natDegree_pow,natDegree_X_sub_C]
  have hl : (C a + («X»-C m)*C b).natDegree ≤ 1 := by
    refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_mul_C_le ..).trans_eq (natDegree_X_sub_C ..)
  have he : C a + («X»-C m)*C b=0 := by
    by_contra hn
    have := natDegree_le_of_dvd h hn
    omega
  have h₀ := congrArg (eval m) he
  have h₁ := congrArg (eval (m+1)) he
  simp at h₀ h₁
  exact ⟨h₀,by simpa [h₀] using h₁⟩

theorem transport
    (h : V-W ∣ along dx dy V V - along dx dy W W)
    (hs : s≠0) (hF : V-W=C s*((«X»-C m)^2-C t))
    (hV : V = C (dx m)+«X»*C (dy m)+C a*(«X»-C m)^2+C b*(«X»-C m)+C c) :
    dx t+m*dy t=2*b*t ∧ dy t=2*a*t+2*c := by
  have hf := along_dvd dx dy h
  rw [hF] at hf
  have hh := along_remove dx dy hs hf
  have key : («X»-C m)^2-C t ∣ C (dx t+m*dy t-2*b*t) + («X»-C m)*C (dy t-(2*a*t+2*c)) := by
    convert dvd_sub (dvd_mul_left ((«X»-C m)^2-C t) (2*C a*(«X»-C m)+2*C b)) hh using 1
    simp only [along,hV,map_sub,map_add,map_mul,map_ofNat,dc_C,dc_X,pow_two,
      Derivation.leibniz,smul_eq_mul,derivative_mul,derivative_C,derivative_X]
    ring
  obtain ⟨h₁,h₂⟩ := zero_low key
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option Elab.async false
open Polynomial
section
variable {K : Type} [Field K] [CharP K 2130706433]
section
variable {d : Derivation ℤ K K} {w : K} {A B F P Q R «Z» L : K[X]}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
theorem split_riccati
    (hw : w≠0) (hs : d w≠0) (ha : dc d A=0) (hb : dc d B=0)
    (hp : dc d P=0) (hq : dc d Q=0) (hr : dc d R=0)
    (hF : F=A*C w^2-B) (hn : ¬ F∣A) (hN : F≠0) (hAB : A-B≠0)
    (h₁ : (A*(A*Q+B*P)^2-B*(A*R)^2).natDegree<2130706433)
    (h₂ : ((A*R)^2).natDegree<2130706433)
    (hv : F*«Z»+C w*(P*C w^2+Q+C w*R)=0)
    (ht : P+Q+R+L*(A-B)=0) :
    «Z»=C w*L ∧ P= -A*L ∧ Q=B*L ∧ R=0 := by
  have hh : F∣(A*Q+B*P)+C w*(A*R) := by
    have hd : F∣P*C w^2+Q+C w*R := by
      apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hw)).dvd_mul_left.mp
      rw [show C w*(P*C w^2+Q+C w*R)= -(F*«Z») by linear_combination hv]
      exact dvd_neg.mpr (dvd_mul_right ..)
    convert dvd_sub (dvd_mul_of_dvd_right hd A) (dvd_mul_right F P) using 1
    rw [hF];ring
  obtain ⟨h₃,h₄⟩ := odd_separation hw hs ha hb hF hn
    (by simp [Derivation.leibniz,ha,hb,hp,hq]) (by simp [Derivation.leibniz,ha,hr]) h₁ h₂ hh
  have ha' : A≠0 := fun hz => hn (hz.symm ▸ dvd_zero F)
  have hR := (mul_eq_zero.mp h₄).resolve_left ha'
  have hP : P= -A*L := by
    apply mul_left_cancel₀ hAB
    linear_combination A*ht-h₃-A*hR
  have hQ : Q=B*L := by linear_combination ht-hP-hR
  exact ⟨mul_left_cancel₀ hN (by rw [hP,hQ,hR,hF] at hv;rw [hF];linear_combination hv),hP,hQ,hR⟩

variable {dx dy : Derivation ℤ K K} {V W U «Y» r I J : K[X]}

def bare (dx dy : Derivation ℤ K K) (P : K[X]) := dc dx P+«X»*dc dy P
def first (dx dy : Derivation ℤ K K) («Y» I r A : K[X]) :=
  bare dx dy A + A*«Y».derivative + «Y»*A.derivative + I*A - r*A
def rest (dx dy : Derivation ℤ K K) («Y» I J A B : K[X]) :=
  along dx dy «Y» «Y»+I*«Y»+J+2*(A*B.derivative+B*A.derivative)

omit [CharP K 2130706433] in
theorem expand_left (hw : w≠0)
    (he : V=«Y»+A*C w+B*C w⁻¹)
    (hv : along dx dy V V+I*V+J=r*(A*C w-B*C w⁻¹)) :
    (A*C w^2-B)*(C (dx w)+«X»*C (dy w)+A.derivative*C w^2-B.derivative)+
      C w*(first dx dy «Y» I r A*C w^2+first dx dy «Y» I (-r) B+C w*rest dx dy «Y» I J A B)=0 := by
  have h₁ : C w*C w⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ hw,map_one]
  have h₂ (d : Derivation ℤ K K) : C w^2*C (d w⁻¹)= -C (d w) := by
    have hh := congrArg d (mul_inv_cancel₀ hw)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at hh
    rw [←map_pow,←map_mul,←map_neg]
    apply congrArg C
    linear_combination w*hh-d w*(mul_inv_cancel₀ hw)
  rw [he] at hv
  simp only [along,Derivation.leibniz,map_add,smul_eq_mul,dc_C,derivative_mul,derivative_C] at hv
  unfold first bare rest along
  linear_combination C w^2*hv-
    (C w*(dc dx B+«X»*dc dy B+«Y»*B.derivative+B*«Y».derivative+I*B+r*B)+
      C w^2*(A*B.derivative+B*A.derivative)+B*B.derivative*(C w*C w⁻¹+1))*h₁-
      B*h₂ dx-«X»*B*h₂ dy

omit [CharP K 2130706433] in
theorem expand_right
    (he : W=«Y»+A+B)
    (hv : along dx dy W W+I*W+J= -r*(A-B)) :
    first dx dy «Y» I r A+first dx dy «Y» I (-r) B+rest dx dy «Y» I J A B+
      (A.derivative-B.derivative+2*r)*(A-B)=0 := by
  rw [he] at hv
  simp only [along,map_add] at hv
  unfold first bare rest along
  linear_combination hv

end
section
variable {dx dy ds dt : Derivation ℤ K K} {w k : K} {A B V W U T F «Y» r : K[X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Axes (dx dy ds dt : Derivation ℤ K K) : Prop where
  xy : Comm dx dy
  sx : Comm ds dx
  sy : Comm ds dy
  tx : Comm dt dx
  ty : Comm dt dy

omit [CharP K 2130706433] in
theorem Comm.dc {d e : Derivation ℤ K K} (h : Comm d e) («Z» : K[X]) :
    Shore.dc d (Shore.dc e «Z»)=Shore.dc e (Shore.dc d «Z») := by
  ext i
  exact h («Z».coeff i)

omit [CharP K 2130706433] in
private theorem zero_coeff {d : Derivation ℤ K K} (h : dc d F=0) (n : ℕ) :
    d (F.coeff n)=0 := by rw [←dc_coeff,h,coeff_zero]

omit [CharP K 2130706433] in
private theorem scale_coeff {d : Derivation ℤ K K} (h : dc d F=C k*F) (n : ℕ) :
    d (F.coeff n)=k*F.coeff n := by rw [←dc_coeff,h,coeff_C_mul]

theorem Basis.vertex_of_riccati (p : Basis V W U T «Y» A B w)
    (hF : (V-W).natDegree=2) (ha : A.natDegree≤2) (hb : B.natDegree≤2)
    (hr : r.natDegree≤1) (hn : r≠0)
    (h : Axes dx dy ds dt) (hk : k≠0) (hs : ds w≠0) (ht : dt w= -k*w)
    (hsY : dc ds «Y»=0) (htY : dc dt «Y»=0)
    (hsr : dc ds r=0) (htr : dc dt r=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hR : C (dx w)+«X»*C (dy w)+A.derivative*C w^2-B.derivative =
       C w*(A.derivative-B.derivative+2*r)) :
    ∃ m, Vertex dx dy V W A B r w m := by
  obtain ⟨hA,hB⟩ := p.static_left hsY hsW hsT
  obtain ⟨hA',hB'⟩ := p.static_right htY htV htU ht
  rw [←map_neg] at hB'
  have hs₂ : ds 2=0 := by rw [show (2:K)=1+1 by ring];simp
  have ht₂ : dt 2=0 := by rw [show (2:K)=1+1 by ring];simp
  refine vertex p hF ha hb hr hn
    ⟨?_,zero_coeff hA 1,zero_coeff hB 1,zero_coeff hsr 0,scale_coeff hA' 1,scale_coeff hB' 1,
    zero_coeff htr 0,h.sx,h.tx⟩
    ⟨?_,?_,?_,zero_coeff hsr 1,?_,?_,zero_coeff htr 1,h.sy,h.ty⟩ h.xy hk hs ht
  · have hh := congrArg (fun P : K[X] => P.coeff 0) hR
    simp [←map_pow,coeff_derivative,
      ←map_ofNat C 2] at hh
    linear_combination hh
  · have hh := congrArg (fun P : K[X] => P.coeff 1) hR
    simp [←map_pow,coeff_mul_C,coeff_C_mul,coeff_derivative,
      ←map_ofNat C 2] at hh
    linear_combination hh
  · simp [Derivation.leibniz,hs₂,zero_coeff hA]
  · simp [Derivation.leibniz,hs₂,zero_coeff hB]
  · rw [Derivation.leibniz,scale_coeff hA',ht₂,smul_eq_mul,smul_eq_mul];ring
  · rw [Derivation.leibniz,scale_coeff hB',ht₂,smul_eq_mul,smul_eq_mul];ring

end
end
section
variable {K : Type} [Field K]
variable {dx dy ds dt : Derivation ℤ K K} {w k : K} {A B V W U T F «Y» r I J P Q R : K[X]}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
private theorem fixedX (d : Derivation ℤ K K) : dc d «X»=0 := by
  ext n
  rw [dc_coeff,coeff_X,coeff_zero]
  split <;> simp

private theorem fixed_derivative (h : dc ds P=0) : dc ds P.derivative=0 := by
  ext n
  rw [dc_coeff,coeff_derivative,Derivation.leibniz,←dc_coeff,h]
  simp

private theorem fixed_first (h : Axes dx dy ds dt) (hy : dc ds «Y»=0) (hi : dc ds I=0)
    (hr : dc ds r=0) (ha : dc ds A=0) :
    dc ds (first dx dy «Y» I r A)=0 := by
  simp [first,bare,Derivation.leibniz,h.sx.dc _,h.sy.dc _,fixedX,fixed_derivative ha,
    fixed_derivative hy,hy,hi,hr,ha]

private theorem fixed_rest (h : Axes dx dy ds dt) (hy : dc ds «Y»=0) (hi : dc ds I=0)
    (hj : dc ds J=0) (ha : dc ds A=0) (hb : dc ds B=0) :
    dc ds (rest dx dy «Y» I J A B)=0 := by
  have ht : dc ds 2=0 := by rw [show (2:K[X])=1+1 by ring];simp
  simp [rest,along,Derivation.leibniz,h.sx.dc _,h.sy.dc _,fixedX,fixed_derivative ha,
    fixed_derivative hb,fixed_derivative hy,hy,hi,hj,ha,hb,ht]

private theorem bare_cap (dx dy : Derivation ℤ K K) (ha : A.natDegree≤2) :
    (bare dx dy A).natDegree≤3 := by
  refine (natDegree_add_le ..).trans (max_le ((dc_width ..).trans (by omega))
    ((natDegree_mul_le ..).trans ?_))
  rw [natDegree_X]
  have := dc_width dy A
  omega

private theorem first_cap (dx dy : Derivation ℤ K K)
    (hy : «Y».natDegree≤2) (hi : I.natDegree≤1) (hr : r.natDegree≤1) (ha : A.natDegree≤2) :
    (first dx dy «Y» I r A).natDegree≤4 := by
  apply (natDegree_sub_le ..).trans
  refine max_le ((natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le ((bare_cap _ _ ha).trans Dp)
      ((natDegree_mul_le ..).trans ?_))) ((natDegree_mul_le ..).trans ?_)))
    ((natDegree_mul_le ..).trans ?_))) ((natDegree_mul_le ..).trans ?_)
  all_goals have := natDegree_derivative_le «Y»;have := natDegree_derivative_le A;omega

private theorem rest_cap [CharP K 2130706433] (dx dy : Derivation ℤ K K)
    (hy : «Y».natDegree≤2) (hi : I.natDegree≤1) (hj : J.natDegree≤3)
    (ha : A.natDegree≤2) (hb : B.natDegree≤2) :
    (rest dx dy «Y» I J A B).natDegree≤4 := by
  have ht («Z» : K[X]) : (2*«Z»).natDegree=«Z».natDegree := by
    rw [←map_ofNat C 2,natDegree_C_mul two_ne]
  unfold rest
  rw [show along dx dy «Y» «Y»=bare dx dy «Y»+«Y»*«Y».derivative from rfl]
  apply (natDegree_add_le ..).trans
  rw [ht]
  refine max_le ((natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le ((bare_cap _ _ hy).trans Dp)
      ((natDegree_mul_le ..).trans ?_))) ((natDegree_mul_le ..).trans ?_))) (by omega)))
    ((natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_)))
  all_goals have := natDegree_derivative_le «Y»;have := natDegree_derivative_le A;have := natDegree_derivative_le B;omega

private theorem caps (ha : A.natDegree≤2) (hb : B.natDegree≤2)
    (hp : P.natDegree≤4) (hq : Q.natDegree≤4) (hr : R.natDegree≤4) :
    (A*(A*Q+B*P)^2-B*(A*R)^2).natDegree<2130706433 ∧
      ((A*R)^2).natDegree<2130706433 := by
  have ht : (A*Q+B*P).natDegree≤6 := (natDegree_add_le ..).trans
    (max_le ((natDegree_mul_le ..).trans (by omega)) ((natDegree_mul_le ..).trans (by omega)))
  have hl : (A*R).natDegree≤A.natDegree+R.natDegree := natDegree_mul_le
  constructor
  · refine (natDegree_sub_le ..).trans_lt (max_lt ((natDegree_mul_le ..).trans_lt ?_)
      ((natDegree_mul_le ..).trans_lt ?_)) <;> rw [natDegree_pow] <;> omega
  rw [natDegree_pow];omega

theorem Basis.vertex_of_conic [CharP K 2130706433] (p : Basis V W U T «Y» A B w)
    (hF : (V-W).natDegree=2) (ha : A.natDegree≤2) (hb : B.natDegree≤2)
    (hy : «Y».natDegree≤2) (hi : I.natDegree≤1) (hj : J.natDegree≤3)
    (hr : r.natDegree≤1) (hn : r≠0)
    (h : Axes dx dy ds dt) (hk : k≠0) (hs : ds w≠0) (ht : dt w= -k*w)
    (hsY : dc ds «Y»=0) (htY : dc dt «Y»=0)
    (hsr : dc ds r=0) (htr : dc dt r=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hsI : dc ds I=0) (hsJ : dc ds J=0)
    (hV : along dx dy V V+I*V+J=r*U)
    (hW : along dx dy W W+I*W+J=r*T)
    (hU : U.natDegree=2) (hT : T≠0)
    (hp : IsCoprime (V-W) (r*U+r*T)) :
    ∃ m, Vertex dx dy V W A B r w m := by
  obtain ⟨hA,hB⟩ := p.static_left hsY hsW hsT
  have hC := caps ha hb (first_cap dx dy hy hi hr ha)
    (first_cap dx dy hy hi (r:=-r) (by rw [natDegree_neg];exact hr) hb)
    (rest_cap dx dy hy hi hj ha hb)
  have hD : (A*C w^2-B).natDegree=2 := by
    have he : A*C w^2-B=C w*U := by
      rw [p.up]
      have h₁ : C w*C w⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ p.nonzero,map_one]
      linear_combination B*h₁
    rw [he,natDegree_C_mul p.nonzero,hU]
  have hAB : A-B≠0 := fun e => hT (p.down.trans (sub_eq_zero.mpr (sub_eq_zero.mp e).symm))
  rw [p.up] at hV
  rw [p.down,show r*(B-A)= -r*(A-B) by ring] at hW
  exact p.vertex_of_riccati hF ha hb hr hn h hk hs ht hsY htY hsr htr hsW hsT htV htU
    (split_riccati p.nonzero hs hA hB (fixed_first h hsY hsI hsr hA)
      (fixed_first h hsY hsI (r:=-r) (by rw [map_neg,hsr,neg_zero]) hB)
      (fixed_rest h hsY hsI hsJ hA hB) rfl
      (p.moving rfl (fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega) hp)
      (fun hz => by simp [hz] at hD) hAB hC.1 hC.2
      (expand_left p.nonzero p.left hV) (expand_right p.right hW)).1
end
section
variable {K : Type} [Field K] [CharP K 2130706433]
section
variable {dx dy ds dt : Derivation ℤ K K} {c l : K}
variable {A B V W U T F «Y» r I J P Q R : K[X]}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
private theorem basis_width (p : Basis V W U T «Y» A B c)
    (hw : W.natDegree≤2) (ht : T.natDegree≤2) (hy : «Y».natDegree≤2) :
    A.natDegree≤2 ∧ B.natDegree≤2 := by
  have h₁ : 2*A=W-«Y»-T := by rw [p.right,p.down];ring
  have h₂ : 2*B=W-«Y»+T := by rw [p.right,p.down];ring
  rw [←two_width A,←two_width B,h₁,h₂]
  exact ⟨(natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le hw hy)) ht),
    (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le hw hy)) ht)⟩

omit [CharP K 2130706433] in
private theorem top_live (hc : ds c≠0) (hf : (V-W).natDegree=2) (hu : V.natDegree≤2)
    (hs : dc ds W=0) (ht : dc ds T=0)
    (hl : U=C l*dc ds V) (h : U-T=C c*(V-W)) (hl₀ : l≠0) : U.natDegree=2 := by
  have hh : U.natDegree≤2 := by
    rw [hl];exact (natDegree_C_mul_le ..).trans ((dc_width ..).trans hu)
  by_contra h₀
  have hz : U.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₁ := congrArg (fun p : K[X] => p.coeff 2) hl
  simp only [coeff_C_mul,dc_coeff,hz] at h₁
  have hs₁ := (mul_eq_zero.mp h₁.symm).resolve_left hl₀
  have ht₁ : ds (T.coeff 2)=0 := by rw [←dc_coeff,ht,coeff_zero]
  have hw₁ : ds (W.coeff 2)=0 := by rw [←dc_coeff,hs,coeff_zero]
  have hh' := congrArg (fun p : K[X] => p.coeff 2) h
  simp only [coeff_C_mul,coeff_sub,hz] at hh'
  have hh₁ := congrArg ds hh'
  simp only [map_sub,map_zero,ht₁,hw₁,hs₁,Derivation.leibniz,smul_eq_mul] at hh₁
  have hf' : (V-W).coeff 2≠0 := by
    rw [←hf]
    exact leadingCoeff_ne_zero.mpr (by intro e;simp [e] at hf)
  apply mul_ne_zero hf' hc
  rw [coeff_sub]
  linear_combination -hh₁

private theorem ratio_live (h₁ : c-1≠0) (hc : ds c≠0) : ds ((c+1)/(c-1))≠0 := by
  intro hz
  have h := congrArg ds (div_mul_cancel₀ (c+1) h₁)
  rw [Derivation.leibniz,hz,smul_zero,add_zero,smul_eq_mul,map_sub,map_add,
    Derivation.map_one_eq_zero,sub_zero,add_zero] at h
  have hh := mul_right_cancel₀ hc (show (c+1)/(c-1)*ds c=1*ds c from h.trans (one_mul _).symm)
  have h' := (div_eq_iff h₁).mp hh
  exact two_ne (K:=K) (by linear_combination h')

theorem normalized_vertex (h : Axes dx dy ds dt)
    (hV : V.natDegree≤2) (hW : W.natDegree≤2)
    (hi : I.natDegree≤1) (hj : J.natDegree≤3)
    (hr : r.natDegree≤1) (hn : r≠0)
    (hsY : dc ds «Y»=0) (htY : dc dt «Y»=0)
    (hsr : dc ds r=0) (htr : dc dt r=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hsI : dc ds I=0) (hsJ : dc ds J=0)
    (h₁ : c-1≠0) (h₂ : c+1≠0) (hc : ds c≠0) (hc' : dt c≠0)
    (hl : U-T=C c*(V-W)) (hu : U=C l*dc ds V) (hl' : l≠0)
    (hv : C c*(U+T)=V+W-2*«Y»)
    (hV' : along dx dy V V+I*V+J=r*U)
    (hW' : along dx dy W W+I*W+J=r*T)
    (hT : T≠0) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (r*U+r*T)) :
    ∃ (A B : K[X]) (m : K),
      Basis V W U T «Y» A B ((c+1)/(c-1)) ∧ Vertex dx dy V W A B r ((c+1)/(c-1)) m := by
  obtain ⟨A,B,p⟩ := make_basis h₁ h₂ hl hv
  have hU := top_live hc hF hV hsW hsT hu hl hl'
  have hw : T.natDegree≤2 := by
    rw [show T=U-C c*(V-W) by linear_combination -hl]
    exact (natDegree_sub_le ..).trans (max_le hU.le ((natDegree_C_mul_le ..).trans hF.le))
  have hy : «Y».natDegree≤2 := by
    rw [←two_width «Y»,show 2*«Y»=V+W-C c*(U+T) by linear_combination hv]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le hV hW))
      ((natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le hU.le hw))))
  obtain ⟨ha,hb⟩ := basis_width p hW hw hy
  let w := (c+1)/(c-1)
  let k := -(dt w)/w
  have hwt : dt w≠0 := ratio_live h₁ hc'
  have hk : k≠0 := div_ne_zero (neg_ne_zero.mpr hwt) p.nonzero
  have ht : dt w= -k*w := by rw [neg_mul,show k*w= -(dt w) from div_mul_cancel₀ _ p.nonzero,neg_neg]
  obtain ⟨m,hm⟩ := p.vertex_of_conic hF ha hb hy hi hj hr hn h hk
    (ratio_live h₁ hc) ht hsY htY hsr htr hsW hsT htV htU hsI hsJ hV' hW' hU hT hp
  exact ⟨A,B,m,p,hm⟩
end
section
variable {dx dy ds dt : Derivation ℤ K K} {c e g j l n : K}
variable {a b V W U T M «Y» r I J : K[X]}
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
theorem fixed_root (hr : r≠0) (ha : dc ds (r^2)=0) : dc ds r=0 := by
  rw [pow_two,Derivation.leibniz,smul_eq_mul] at ha
  apply mul_left_cancel₀ (mul_ne_zero two_poly hr)
  linear_combination ha

omit [CharP K 2130706433] in
theorem fixed_quot (hr : r≠0) (h : dc ds r=0) (hc : dc ds (r*V)=0) : dc ds V=0 := by
  rw [Derivation.leibniz,h,smul_zero,add_zero,smul_eq_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left hr

omit [CharP K 2130706433] in
theorem slope_moves (h : Secant ds a b V W U T M g j) (hm : M≠0)
    (hc : M=C c*r) (hr : dc ds r=0) : ds c≠0 := by
  intro hz
  have hd : dc ds M=0 := by rw [hc,Derivation.leibniz,dc_C,hz,hr];simp
  rw [h.scales] at hd
  exact mul_ne_zero (C_ne_zero.mpr h.moves) hm hd

theorem fix_center (hr : r≠0) (h : dc ds r=0)
    (hb : dc ds (r^2*(-2*«Y»))=0) : dc ds «Y»=0 := by
  have h₂ : dc ds (r^2)=0 := by simp [pow_two,Derivation.leibniz,h]
  have hh := fixed_quot (pow_ne_zero 2 hr) h₂ hb
  exact fixed_quot (neg_ne_zero.mpr two_poly)
    (by rw [show (-2:K[X])= -(1+1) by ring];simp) hh

omit [CharP K 2130706433] in
theorem amplitude (h : Secant ds a b V W U T M g j)
    (hc : M=C c*r) (hc' : c≠0) :
    ∃ (u : K[X]) (p : K), U=r*u ∧ p≠0 ∧ u=C p*dc ds V := by
  refine ⟨C (-c/g)*dc ds V,-c/g,?_,div_ne_zero (neg_ne_zero.mpr hc') h.nonzero,rfl⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr h.nonzero)
  rw [h.ordinate,hc]
  have hs : C g*C (-c/g)= -C c := by rw [←map_mul,mul_div_cancel₀ _ h.nonzero,map_neg]
  linear_combination -r*dc ds V*hs

theorem secant_vertex (h : Axes dx dy ds dt)
    (p : Secant ds a b V W U T M g j) (q : Secant dt a b W V T U M l n)
    (hm : M≠0) (hc : M=C c*r) (ha : a=r^2) (hr : r.natDegree≤1)
    (hV : V.natDegree≤2) (hW : W.natDegree≤2)
    (hi : I.natDegree≤1) (hj : J.natDegree≤3)
    (hsa : dc ds a=0) (hta : dc dt a=0) (hsb : dc ds b=0) (htb : dc dt b=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hsI : dc ds I=0) (hsJ : dc ds J=0) (he : e≠0) (hse : ds e=0) (hte : dt e=0)
    (hV' : along dx dy V V+I*V+J=C e*U)
    (hW' : along dx dy W W+I*W+J=C e*T)
    (hT : T≠0) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (U+T)) :
    ∃ (A B «Y» u t : K[X]) (m : K), U=r*u ∧ T=r*t ∧
      Basis V W u t «Y» A B ((c+1)/(c-1)) ∧
      Vertex dx dy V W A B (C e*r) ((c+1)/(c-1)) m := by
  have hn : r≠0 := right_ne_zero_of_mul (show C c*r≠0 from hc ▸ hm)
  have hc' : c≠0 := C_ne_zero.mp (left_ne_zero_of_mul (show C c*r≠0 from hc ▸ hm))
  rw [ha] at hsa hta
  have hsr := fixed_root hn hsa
  have htr := fixed_root hn hta
  have hs := slope_moves p hm hc hsr
  have ht := slope_moves q hm hc htr
  have h₁ : c-1≠0 := fun hz => hs (by rw [sub_eq_zero.mp hz];simp)
  have h₂ : c+1≠0 := fun hz => hs (by rw [eq_neg_of_add_eq_zero_left hz];simp)
  obtain ⟨u,o,hu,ho,hu'⟩ := amplitude p hc hc'
  obtain ⟨t,z,ht',_,_⟩ := amplitude q hc hc'
  have hl : u-t=C c*(V-W) := by
    apply mul_left_cancel₀ hn
    have hh := p.left
    rw [hu,ht',hc] at hh
    linear_combination hh
  let «Y» := (V+W-C c*(u+t))*C (2:K)⁻¹
  have hy : C c*(u+t)=V+W-2*«Y» := by
    have h₂ : 2*C (2:K)⁻¹=1 := by rw [←map_ofNat C 2,←map_mul,mul_inv_cancel₀ two_ne,map_one]
    unfold «Y»
    linear_combination (V+W-C c*(u+t))*h₂
  have hb : b=r^2*(-2*«Y») := by
    have hh := p.right
    rw [hu,ht',hc,ha] at hh
    linear_combination r^2*hy-hh
  rw [hb] at hsb htb
  rw [hu] at htU hV'
  rw [ht'] at hsT hW' hT
  have hP : IsCoprime (V-W) (C e*r*u+C e*r*t) := by
    rw [show C e*r*u+C e*r*t=C e*(U+T) by rw [hu,ht'];ring]
    exact (isCoprime_mul_unit_left_right (x:=C e) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr he)) (V-W) (U+T)).mpr hp
  obtain ⟨A,B,m,H₁,H₂⟩ := normalized_vertex (r:=C e*r) (I:=I) (J:=J) (T:=t) (U:=u) («Y»:=«Y») h hV hW hi hj
    ((natDegree_C_mul_le ..).trans hr) (mul_ne_zero (C_ne_zero.mpr he) hn)
    (fix_center hn hsr hsb) (fix_center hn htr htb)
    (by simp [Derivation.leibniz,dc_C,hsr,hse])
    (by simp [Derivation.leibniz,dc_C,htr,hte])
    hsW (fixed_quot hn hsr hsT) htV (fixed_quot hn htr htU) hsI hsJ h₁ h₂ hs ht hl hu' ho hy
    (by rw [mul_assoc];exact hV') (by rw [mul_assoc];exact hW') (right_ne_zero_of_mul hT) hF hP
  exact ⟨A,B,«Y»,u,t,m,hu,ht',H₁,H₂⟩
end
end
section
variable {K L : Type} [Field K] [Field L]
section
variable {dx dy ds dt : Derivation ℤ K K} {e g j : K}
variable {a b V W U T M «Y» r I J : K[X]}
variable (ι : K →+* L) (D : Derivation ℤ K K → Derivation ℤ L L)
    (hd : ∀ d y, D d (ι y)=ι (d y))
local notation "ψ" => (mapRingHom ι)
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
include hd in
theorem lift_dc (d : Derivation ℤ K K) (P : K[X]) :
    dc (D d) (ψ P)=ψ (dc d P) := by
  ext z
  simp only [coe_mapRingHom,dc_coeff,coeff_map,hd]

include hd in
theorem lift_fixed (d : Derivation ℤ K K) {P : K[X]} (hp : dc d P=0) :
    dc (D d) (ψ P)=0 := by rw [lift_dc ι D hd,hp,map_zero]

include hd in
theorem lift_secant (p : Secant ds a b V W U T M g j) :
    Secant (D ds) (ψ a) (ψ b) (ψ V) (ψ W) (ψ U) (ψ T) (ψ M) (ι g) (ι j) := by
  have hc (t : K) : ψ (C t)=C (ι t) := map_C ι
  refine ⟨?_,?_,(map_ne_zero_iff ι ι.injective).mpr p.nonzero,
    (map_ne_zero_iff ι ι.injective).mpr p.moves,?_,?_,?_⟩
  · simpa only [map_sub,map_mul] using congrArg ψ p.left
  · simpa only [map_add,map_mul] using congrArg ψ p.right
  · rw [lift_dc ι D hd,p.scales,map_mul,hc]
  · rw [lift_dc ι D hd]
    simpa only [map_mul,hc,map_neg] using congrArg ψ p.ordinate
  · simpa only [map_mul,map_sub,hc,map_pow,map_ofNat] using congrArg ψ p.conic

include hd in
theorem lift_along (hV : along dx dy V V+I*V+J=C e*U) :
    along (D dx) (D dy) (ψ V) (ψ V)+ψ I*ψ V+ψ J=C (ι e)*ψ U := by
  have hc : ψ (C e)=C (ι e) := map_C ι
  have hx : ψ «X»=«X» := map_X ι
  have hD : ψ V.derivative=derivative (ψ V) := (derivative_map ..).symm
  unfold along at hV ⊢
  rw [lift_dc ι D hd,lift_dc ι D hd]
  simpa only [map_add,map_mul,hx,hc,hD] using congrArg ψ hV

theorem scalar_root (p : Secant ds a b V W U T M g j) (ha : a≠0) :
    ∃ q : K, q≠0 ∧ a=C q*M^2 ∧ M≠0 := by
  let q := (g-2*j)/g
  have he : a=C q*M^2 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr p.nonzero)
    rw [←mul_assoc,←map_mul,show g*q=g-2*j from mul_div_cancel₀ _ p.nonzero,
      map_sub,map_mul,map_ofNat]
    linear_combination -p.conic
  have h₀ : C q*M^2≠0 := he ▸ ha
  exact ⟨q,C_ne_zero.mp (left_ne_zero_of_mul h₀),he,
    fun hz => (right_ne_zero_of_mul h₀) (by rw [hz];simp)⟩

end
section
variable {dx dy : Derivation ℤ K K} {e z u m w : K}
variable {a b V W A B M : K[X]}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
private theorem motion_ratio (D : Derivation ℤ K K)
    (hu : u≠0) (hu₁ : u⁻¹-1≠0) (hw : w≠1)
    (he : w=(u⁻¹+1)/(u⁻¹-1)) (hd : D w=0) : D (u^2)=0 := by
  have hx := congrArg D ((eq_div_iff hu₁).mp he)
  rw [Derivation.leibniz,hd,smul_zero,add_zero,smul_eq_mul,map_sub,map_add,
    Derivation.map_one_eq_zero,add_zero,sub_zero] at hx
  have hi : D u⁻¹=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
    linear_combination hx
  have hy := congrArg D (mul_inv_cancel₀ hu)
  rw [Derivation.leibniz,hi,smul_zero,zero_add,smul_eq_mul,Derivation.map_one_eq_zero] at hy
  rw [pow_two,Derivation.leibniz,(mul_eq_zero.mp hy).resolve_left (inv_ne_zero hu)]
  simp

private theorem ratio_live_sq [CharP K 2130706433] (D : Derivation ℤ K K)
    (hu : u≠0) (hu₁ : u⁻¹-1≠0) (he : w=(u⁻¹+1)/(u⁻¹-1)) (hd : D w≠0) :
    D (u^2)≠0 := by
  intro hz
  have h₁ : D u=0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne hu)
    rw [pow_two,Derivation.leibniz,smul_eq_mul] at hz
    linear_combination hz
  have hy := congrArg D (mul_inv_cancel₀ hu)
  rw [Derivation.leibniz,h₁,smul_zero,add_zero,smul_eq_mul,Derivation.map_one_eq_zero] at hy
  have hi := (mul_eq_zero.mp hy).resolve_left hu
  have hx := congrArg D ((eq_div_iff hu₁).mp he)
  rw [Derivation.leibniz,map_sub,map_add,hi,Derivation.map_one_eq_zero,sub_zero,
      add_zero,smul_zero,zero_add,smul_eq_mul] at hx
  exact mul_ne_zero hu₁ hd hx

theorem Vertex.center [CharP K 2130706433] (p : Vertex dx dy V W A B (C e*(C u*M)) w m)
    (hw : w≠0) (hu : u≠0) (hu₁ : u⁻¹-1≠0) (hw' : w≠1)
    (he : w=(u⁻¹+1)/(u⁻¹-1)) :
    M.coeff 1≠0 ∧ m= -(M.coeff 0)/(M.coeff 1) ∧
    (V-W).derivative.eval m=0 ∧ dx (u^2)+m*dy (u^2)=0 ∧ dy (u^2)≠0 := by
  have hl := p.slope
  rw [coeff_C_mul,coeff_C_mul] at hl
  have hm : M.coeff 1≠0 := right_ne_zero_of_mul (right_ne_zero_of_mul hl)
  have hn : e≠0 := left_ne_zero_of_mul hl
  refine ⟨hm,?_,?_,?_,ratio_live_sq dy hu hu₁ he p.live⟩
  · have hh := congrArg (fun «Z» : K[X] => «Z».coeff 0) p.root
    simp [coeff_C_mul] at hh
    apply (eq_div_iff hm).mpr
    apply mul_left_cancel₀ (mul_ne_zero hn hu)
    linear_combination hh
  · have hh := congrArg (fun «Z» : K[X] => «Z».derivative.eval m) p.difference
    simp [pow_two,derivative_mul] at hh
    simpa using hh.resolve_left hw
  · exact motion_ratio (dx+m • dy) hu hu₁ hw' he p.invariant

variable {d : Derivation ℤ K K} {j q : K}
private theorem squash (hm : M≠0) (_hq : q≠0)
    (ha : a=C q*M^2) (hs : dc d a=0) (hd : dc d M=C j*M) :
    d q= -2*j*q := by
  rw [ha,pow_two,Derivation.leibniz,Derivation.leibniz,hd,dc_C] at hs
  simp only [smul_eq_mul] at hs
  apply C_injective
  apply mul_right_cancel₀ (mul_ne_zero hm hm)
  simp only [map_mul,map_neg,map_ofNat]
  linear_combination hs

theorem fixed_parameter (hm : M.coeff 1≠0) (hd : dc d M=C j*M)
    (he : m= -(M.coeff 0)/(M.coeff 1)) : d m=0 := by
  have ha (n : ℕ) : d (M.coeff n)=j*M.coeff n := by rw [←dc_coeff,hd,coeff_C_mul]
  have h₁ := (eq_div_iff hm).mp he
  have h₂ := congrArg d h₁
  rw [Derivation.leibniz,map_neg,ha,ha,smul_eq_mul,smul_eq_mul] at h₂
  apply mul_left_cancel₀ hm
  linear_combination h₂-j*h₁

structure Center (dx dy ds dt : Derivation ℤ K K) (a M V W : K[X]) (q m : K) : Prop where
  slope : M.coeff 1≠0
  point : m= -(M.coeff 0)/(M.coeff 1)
  staticS : ds m=0
  staticT : dt m=0
  contact : (V-W).derivative.eval m=0
  scalar : a=C q*M^2
  varyS : ds q≠0
  varyT : dt q≠0
  live : dy q≠0
  invariant : dx q+m*dy q=0

variable [CharP K 2130706433]
theorem descend {ds dt : Derivation ℤ K K} {n : K}
    (ι : K →+* L) (D : Derivation ℤ K K → Derivation ℤ L L)
    (hd : ∀ d y, D d (ι y)=ι (d y))
    (hm : M≠0) (hq : q≠0) (ha : a=C q*M^2)
    (hsa : dc ds a=0) (hta : dc dt a=0)
    (hs : dc ds M=C j*M) (ht : dc dt M=C n*M) (hj : j≠0) (hn : n≠0)
    (x : L) (h₁ : (M.map ι).coeff 1≠0)
    (h₂ : x= -((M.map ι).coeff 0)/((M.map ι).coeff 1))
    (h₃ : ((V.map ι)-(W.map ι)).derivative.eval x=0)
    (h₄ : D dx (ι q)+x*D dy (ι q)=0) (h₅ : D dy (ι q)≠0) :
    ∃ m, Center dx dy ds dt a M V W q m := by
  let m := -(M.coeff 0)/(M.coeff 1)
  have h₀ : M.coeff 1≠0 := by rwa [coeff_map,map_ne_zero_iff _ ι.injective] at h₁
  have he : ι m=x := by rw [h₂,coeff_map,coeff_map];simp [m]
  refine ⟨m,h₀,rfl,fixed_parameter h₀ hs rfl,fixed_parameter h₀ ht rfl,?_,ha,?_,?_,?_,?_⟩
  · rw [←he,←Polynomial.map_sub,derivative_map,eval_map_apply,map_eq_zero_iff _ ι.injective] at h₃
    exact h₃
  · rw [squash hm hq ha hsa hs]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne) hj) hq
  · rw [squash hm hq ha hta ht]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne) hn) hq
  · rwa [hd,map_ne_zero_iff _ ι.injective] at h₅
  · rw [←he,hd,hd,←map_mul,←map_add,map_eq_zero_iff _ ι.injective] at h₄
    exact h₄
end
end
section
variable {K : Type} [Field K] [CharP K 2130706433]
variable {dx dy ds dt : Derivation ℤ K K} {e g j l n : K}
variable {a b V W U T M I J : K[X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem first_integral (h : Axes dx dy ds dt)
    (p : Secant ds a b V W U T M g j) (q : Secant dt a b W V T U M l n)
    (ha : a≠0) (hr : M.natDegree≤1)
    (hV : V.natDegree≤2) (hW : W.natDegree≤2)
    (hi : I.natDegree≤1) (hj : J.natDegree≤3)
    (hsa : dc ds a=0) (hta : dc dt a=0) (hsb : dc ds b=0) (htb : dc dt b=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hsI : dc ds I=0) (hsJ : dc ds J=0) (he : e≠0) (hse : ds e=0) (hte : dt e=0)
    (hV' : along dx dy V V+I*V+J=C e*U)
    (hW' : along dx dy W W+I*W+J=C e*T)
    (hT : T≠0) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (U+T)) :
    ∃ z m : K, Center dx dy ds dt a M V W z m := by
  obtain ⟨z,hz,h₀,hm⟩ := scalar_root p ha
  obtain ⟨L,_,ι,u,D,hu,hd,hcomm⟩ := quadratic_field hz
  have : CharP L 2130706433 := charP_of_injective_ringHom ι.injective _
  let ψ := mapRingHom ι
  have hinj : Function.Injective ψ := Polynomial.map_injective ι ι.injective
  have hdg (P : K[X]) : (ψ P).natDegree=P.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
  have hu' : u≠0 := fun hh => ((map_ne_zero_iff ι ι.injective).mpr hz)
    (by rw [←hu,hh];simp)
  let r := C u*ψ M
  have hc : ψ M=C u⁻¹*r := by
    unfold r
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hu',map_one,one_mul]
  have ha' : ψ a=r^2 := by
    rw [h₀,map_mul,map_pow,show ψ (C z)=C (ι z) from map_C ι,←hu,map_pow]
    exact (mul_pow _ _ 2).symm
  have hh : Axes (D dx) (D dy) (D ds) (D dt) :=
    ⟨hcomm _ _ h.xy,hcomm _ _ h.sx,hcomm _ _ h.sy,hcomm _ _ h.tx,hcomm _ _ h.ty⟩
  have hs {P : K[X]} (hP : dc ds P=0) := lift_fixed ι D hd ds hP
  have ht {P : K[X]} (hP : dc dt P=0) := lift_fixed ι D hd dt hP
  have hs' := lift_secant ι D hd p
  have ht' := lift_secant ι D hd q
  have hm' : ψ M≠0 := (map_ne_zero_iff ψ hinj).mpr hm
  have hf : (ψ V-ψ W).natDegree=2 := by rw [←map_sub,hdg,hF]
  have hp' : IsCoprime (ψ V-ψ W) (ψ U+ψ T) := by rw [←map_sub,←map_add];exact hp.map ψ
  obtain ⟨A,B,«Y»,v,t,x,_,_,p',v'⟩ := secant_vertex hh hs' ht' hm' hc ha'
    ((natDegree_C_mul_le ..).trans ((hdg M).le.trans hr)) ((hdg V).le.trans hV)
    ((hdg W).le.trans hW) ((hdg I).le.trans hi) ((hdg J).le.trans hj)
    (hs hsa) (ht hta) (hs hsb) (ht htb) (hs hsW) (hs hsT) (ht htV) (ht htU)
    (hs hsI) (hs hsJ) ((map_ne_zero_iff ι ι.injective).mpr he)
    (by rw [hd,hse,map_zero]) (by rw [hd,hte,map_zero])
    (lift_along ι D hd hV') (lift_along ι D hd hW') ((map_ne_zero_iff ψ hinj).mpr hT) hf hp'
  have hsr : dc (D ds) r=0 := fixed_root (mul_ne_zero (C_ne_zero.mpr hu') hm')
    (by rw [←ha'];exact hs hsa)
  have hdu := slope_moves hs' hm' hc hsr
  have h₁ : u⁻¹-1≠0 := fun h₁ => hdu (by rw [sub_eq_zero.mp h₁];simp)
  have hw : (u⁻¹+1)/(u⁻¹-1)≠1 := by
    intro h'
    have hx := (div_eq_iff h₁).mp h'
    exact two_ne (K:=L) (by linear_combination hx)
  obtain ⟨hn,hx,hv,hy,hmv⟩ := v'.center p'.nonzero hu' h₁ hw rfl
  rw [hu] at hy hmv
  exact ⟨z,descend ι D hd hm hz h₀ hsa hta p.scales q.scales p.moves q.moves x hn hx hv hy hmv⟩
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Vertical
section
open MvPolynomial (degreeOf pderiv)
variable {k K : Type} [Field k] [Field K] {P Q : Form k}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
variable {d : Derivation ℤ K K} {m : Form k →+* K} {i : Fin 4}
variable {V J U : K[X]}
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500
theorem dc_last (hd : ∀ F : Form k, d (m F)=m (pderiv 3 F)) (F : Form k) :
    dc d (column 3 m F) = column 3 m (pderiv 3 F) := by
  have hc : dc d (Polynomial.X : K[X])=0 := by
    ext n;rw [dc_coeff,coeff_X,coeff_zero];split <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack,dc_C,hd,MvPolynomial.pderiv_C]
  | add A B ha hb => simp only [map_add,ha,hb]
  | mul_X A j ha =>
    have hx : dc d (column 3 m (Y₀ j))=column 3 m (pderiv 3 (Y₀ j)) := by
      fin_cases j <;> simp [column,pack,dc_C,hd,hc,MvPolynomial.pderiv_X,Pi.single_apply]
    rw [MvPolynomial.pderiv_mul,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ha,hx,
      map_add,map_mul,map_mul]
    ring

theorem dc_cross (hd : ∀ F : Form k, d (m F)=m (pderiv 3 F)) (F : Form k) :
    dc d (column 2 m F)=0 := by
  have hc : dc d (Polynomial.X : K[X])=0 := by
    ext n;rw [dc_coeff,coeff_X,coeff_zero];split <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack,dc_C,hd,MvPolynomial.pderiv_C]
  | add A B ha hb => simp only [map_add,ha,hb,add_zero]
  | mul_X A j ha =>
    have hx : dc d (column 2 m (Y₀ j))=0 := by
      fin_cases j <;> simp [column,pack,dc_C,hd,hc,MvPolynomial.pderiv_X,Pi.single_apply]
    rw [map_mul,Derivation.leibniz,ha,hx,smul_zero,smul_zero,add_zero]

theorem dc_free (hd : ∀ F : Form k, d (m F)=m (pderiv i F)) (hi : i=2 ∨ i=3)
    {F : Form k} (hF : degreeOf 3 F=0) : dc d (column 3 m F)=0 := by
  rcases hi with rfl|rfl
  · exact dc_right hd F
  rw [←column_free 2 m hF,dc_cross hd]

theorem Side.left_const (h : Side m 2 P Q H V J U)
    (hd : ∀ F : Form k, d (m F)=m (pderiv 3 F))
    (hn : column 2 m Q≠0) : dc d V=0 ∧ dc d U=0 := by
  have hv := congrArg (dc d) h.slope
  have hu := congrArg (dc d) h.value
  rw [dc_cross hd,Derivation.leibniz,dc_cross hd,smul_eq_mul,smul_zero,add_zero] at hv
  rw [dc_cross hd,←map_pow,Derivation.leibniz,dc_cross hd,smul_eq_mul,smul_zero,add_zero,map_pow] at hu
  exact ⟨(mul_eq_zero.mp hv.symm).resolve_left hn,
    (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ hn)⟩

theorem diff_last [CharP k 2130706433] [Infinite k] (σ : k →+* k)
    (hi : Function.Injective m) (hd : ∀ F : Form k, d (m F)=m (pderiv 3 F))
    (hpq : Aster71.Plane.Quad.Dense.Prepared P Q)
    (h₁ : degreeOf 3 P<2130706433) (h₂ : degreeOf 3 Q<2130706433)
    (he : column 3 m (MvPolynomial.map σ P)=column 3 m (MvPolynomial.map σ Q)*V) :
    dc d V≠0 := by
  intro hz
  have hv := congrArg (dc d) he
  rw [Derivation.leibniz,hz,smul_zero,zero_add,smul_eq_mul] at hv
  apply (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr (wronskian hpq h₁ h₂)
  rw [map_sub,map_mul,map_mul,←MvPolynomial.pderiv_map,←MvPolynomial.pderiv_map]
  apply column_injective hi
  rw [map_sub,map_mul,map_mul,←dc_last hd,←dc_last hd,hv,he,map_zero]
  ring

theorem diff_last_extend [Algebra (Form k) K] [IsFractionRing (Form k) K] :
    let ν := algebraMap (Form k) K
    ∃ d : Derivation ℤ K K, ∀ F : Form k, d (ν F)=ν (pderiv 3 F) := by
  intro ν
  let D := (pderiv (R:=k) (σ:=Fin 4) 3).restrictScalars ℤ
  have hi : Function.Injective ν := IsFractionRing.injective ..
  have hf : Fractions ν := by
    intro x
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=Form k) x
    have hn : ν b≠0 := (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hb)
    exact ⟨a,b,hn,(div_eq_iff hn).mp he⟩
  exact hf.extend (D:=D) (by
    intro F hF
    rw [RingHom.mem_ker,map_eq_zero_iff _ hi] at hF
    rw [RingHom.mem_ker,hF,map_zero,map_zero])

end
section
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 1600000
set_option maxRecDepth 15500
theorem twin_secant [CharP K 2130706433] {V W J L₁ U T : K[X]}
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hdet : det H≠0) (hQ : Q≠0)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (p : Side μ 2 P Q H V J U) (q : Side μ 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H W L₁ T)
    (hfn : V-W≠0) (hcop : IsCoprime (V-W) (U+T)) :
    ∃ (ds dt : Derivation ℤ K K) (M : K[X]) (g j l n : K),
      (∀ F : Form k, ds (μ F)=μ (pderiv 2 F)) ∧ (∀ F : Form k, dt (μ F)=μ (pderiv 3 F)) ∧
      dc ds W=0 ∧ dc ds T=0 ∧ dc dt V=0 ∧ dc dt U=0 ∧
      Secant ds (π₃ (discQuad H)) (π₃ (discLin H)) V W U T M g j ∧
      Secant dt (π₃ (discQuad H)) (π₃ (discLin H)) W V T U M l n := by
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hi₃ := column_injective hi
  have hi₂ := left_injective hi
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ hi₂).mpr hQ
  have hs' : π₃ (MvPolynomial.map σ Q)≠0 := (map_ne_zero_iff _ hi₃).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ)
  have hd' : π₃ (discLin H)^2-4*π₃ (discQuad H)*π₃ (discConst H)≠0 := by
    simpa only [det,map_pow,map_sub,map_mul,map_ofNat] using (map_ne_zero_iff _ hi₃).mpr hdet
  obtain ⟨ds,hd⟩ := diff_extend (k:=k) (K:=K)
  obtain ⟨dt,ht⟩ := diff_last_extend (k:=k) (K:=K)
  obtain ⟨hw₀,ht₀⟩ := q.right_const hd hs'
  obtain ⟨hv₀,hu₀⟩ := p.left_const ht hq'
  have hl := diff_live hi hd hvar hpz hqz p.slope
  have hl' := diff_last σ hi ht hvar hpz hqz q.slope
  obtain ⟨ha,hcap⟩ := disc_cap μ hw
  obtain ⟨M,g,j,hsec⟩ := secant_exists (dc_right hd (discQuad H)) (dc_right hd (discLin H))
    (dc_right hd (discConst H)) hl hw₀ ht₀ ha hd' hcap p.conic q.conic hfn hcop
  have hparts (r s : ℕ) : π₂ (part H r s)=π₃ (part H r s) := column_free 2 μ (part_free ..)
  have hA : π₂ (discQuad H)=π₃ (discQuad H) := by
    simp only [discQuad,map_sub,map_pow,map_mul,map_ofNat,hparts]
  have hB : π₂ (discLin H)=π₃ (discLin H) := by
    simp only [discLin,map_sub,map_mul,map_ofNat,hparts]
  have hC : π₂ (discConst H)=π₃ (discConst H) := by
    simp only [discConst,map_sub,map_pow,map_mul,map_ofNat,hparts]
  have hcop' : IsCoprime (W-V) (T+U) := by
    rw [←neg_sub,add_comm T]
    exact hcop.neg_left
  obtain ⟨N,l,n,hsec'⟩ := secant_exists (show dc dt (π₃ (discQuad H))=0 by rw [←hA,dc_cross ht])
    (show dc dt (π₃ (discLin H))=0 by rw [←hB,dc_cross ht])
    (show dc dt (π₃ (discConst H))=0 by rw [←hC,dc_cross ht]) hl' hv₀ hu₀ ha hd' hcap
    q.conic p.conic (by rw [←neg_sub];exact neg_ne_zero.mpr hfn) hcop'
  have heq : M=N := by
    apply mul_right_cancel₀ hfn
    linear_combination -hsec.left-hsec'.left
  exact ⟨ds,dt,M,g,j,l,n,hd,ht,hw₀,ht₀,hv₀,hu₀,hsec,heq.symm ▸ hsec'⟩

end
end
section
open Polynomial
variable {K : Type} [Field K]
variable {V W U T F : K[X]} {s m t a b c : K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem quad_rep (h : F.natDegree≤2) :
    F=C (F.coeff 2)*«X»^2+C (F.coeff 1)*«X»+C (F.coeff 0) := by
  have hh := as_sum_range_C_mul_X_pow' F (show F.natDegree<3 by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at hh
  exact hh.trans (by ring)

private theorem move_center (h₂ : (2 : K)≠0) (h : F.natDegree=2) :
    ∃ s m t : K, s≠0 ∧ F=C s*((«X»-C m)^2-C t) := by
  have hs : F.coeff 2≠0 := by
    rw [←h]
    exact leadingCoeff_ne_zero.mpr (by intro z;simp [z] at h)
  let m := -(F.coeff 1)/(2*F.coeff 2)
  refine ⟨F.coeff 2,m,m^2-F.coeff 0/F.coeff 2,hs,(quad_rep h.le).trans ?_⟩
  have h₁ : F.coeff 1= -2*m*F.coeff 2 := by
    dsimp [m]
    field_simp
  have h₀ : F.coeff 0=(F.coeff 0/F.coeff 2)*F.coeff 2 := (div_mul_cancel₀ _ hs).symm
  nth_rw 1 [h₀]
  nth_rw 1 [h₁]
  simp only [map_sub,map_pow,map_mul,map_neg,map_ofNat]
  ring

variable (dx dy : Derivation ℤ K K)

structure Transport (V W : K[X]) (s m t a b c : K) : Prop where
  nonzero : s≠0
  difference : V-W=C s*((«X»-C m)^2-C t)
  shape : V=C (dx m)+«X»*C (dy m)+C a*(«X»-C m)^2+C b*(«X»-C m)+C c
  base : dx t+m*dy t=2*b*t
  vertical : dy t=2*a*t+2*c

theorem conic_transport (h₂ : (2 : K)≠0)
    (hV : V.natDegree≤2) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (U+T))
    {A B E α β γ : K[X]} (hE : IsUnit E)
    (hu : U=2*E*along dx dy V V+A*V+B)
    (ht : T=2*E*along dx dy W W+A*W+B)
    (hu₂ : U^2=α*V^2+β*V+γ) (ht₂ : T^2=α*W^2+β*W+γ) :
    ∃ s m t a b c : K, Transport dx dy V W s m t a b c := by
  have hd : V-W ∣ U-T := by
    apply hp.dvd_of_dvd_mul_right
    refine ⟨α*(V+W)+β,?_⟩
    rw [mul_comm (U-T),←sq_sub_sq,hu₂,ht₂]
    ring
  have hz : V-W ∣ along dx dy V V - along dx dy W W := by
    have hunit : IsUnit (2*E) := by
      simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr h₂).map (C : K →+* K[X])).mul hE
    refine dvd_trans (b:=2*E*(along dx dy V V - along dx dy W W)) ?_ ?_
    · convert dvd_sub hd (dvd_mul_left (V-W) A) using 1
      rw [hu,ht]
      ring
    · simpa only [one_mul] using (mul_dvd_mul (show 2*E ∣ (1 : K[X]) from hunit.dvd) (dvd_refl (along dx dy V V - along dx dy W W)))
  obtain ⟨s,m,t,hs,hD⟩ := move_center h₂ hF
  let a := V.coeff 2
  let b := V.coeff 1 + 2*m*a - dy m
  let c := V.coeff 0 - dx m - a*m^2 + b*m
  have hR : V=C (dx m)+«X»*C (dy m)+C a*(«X»-C m)^2+C b*(«X»-C m)+C c := by
    refine (quad_rep hV).trans ?_
    simp only [b,c,a,map_sub,map_mul,map_pow,map_add,map_ofNat]
    ring
  exact ⟨s,m,t,a,b,c,hs,hD,hR,(transport dx dy hz hs hD hR).1,(transport dx dy hz hs hD hR).2⟩
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf pderiv eval₂Hom)
variable {k K : Type} [Field k] [Field K]
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
variable {P Q : Form k} {m : Form k →+* K} {H : MvPolynomial (Fin 4) k[X]}
variable {V W J L U T : K[X]} {i : Fin 4}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem extend_axis [Algebra (Form k) K] [IsFractionRing (Form k) K] (j : Fin 4) :
    let μ := algebraMap (Form k) K
    ∃ d : Derivation ℤ K K, ∀ F : Form k, d (μ F)=μ (pderiv j F) := by
  intro μ
  let D := (pderiv (R:=k) (σ:=Fin 4) j).restrictScalars ℤ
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

private theorem dc_axis {d : Derivation ℤ K K} {j : Fin 4}
    (hi : i=2 ∨ i=3) (hj : j=0 ∨ j=1)
    (hd : ∀ F : Form k, d (m F)=m (pderiv j F)) (F : Form k) :
    dc d (column i m F) = column i m (pderiv j F) := by
  have hc : dc d (Polynomial.X : K[X])=0 := by
    ext n;rw [dc_coeff,coeff_X,coeff_zero];split <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack,dc_C,hd]
  | add A B ha hb => simp only [map_add,ha,hb]
  | mul_X A r ha =>
    have hx : dc d (column i m (Y₀ r))=column i m (pderiv j (Y₀ r)) := by
      rcases hj with rfl|rfl <;> rcases hi with rfl|rfl <;> fin_cases r <;>
        simp [column,pack,dc_C,hd,hc,MvPolynomial.pderiv_X]
    rw [MvPolynomial.pderiv_mul,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ha,hx,
      map_add,map_mul,map_mul]
    ring

private theorem dc_slope (F : Form k) :
    derivative (column i m F)=column i m (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [column,pack]
  | add A B ha hb => simp only [map_add,ha,hb]
  | mul_X A r ha =>
    have hx : derivative (column i m (Y₀ r))=column i m (pderiv 2 (Y₀ r)) := by
      fin_cases r <;> simp [column,pack,MvPolynomial.pderiv_X]
    rw [MvPolynomial.pderiv_mul,map_mul,derivative_mul,ha,hx,map_add,map_mul,map_mul]

variable {dx dy : Derivation ℤ K K}

theorem pulse_along
    (hx : ∀ F : Form k, dx (m F)=m (pderiv 0 F))
    (hy : ∀ F : Form k, dy (m F)=m (pderiv 1 F))
    (hi : i=2 ∨ i=3) (hQ : degreeOf 2 Q=0)
    (h : column i m P=column i m Q*V) :
    column i m (pulse P Q)=column i m Q^2*along dx dy V V := by
  have hX : column i m (MvPolynomial.X (σ:=Fin 4) (R:=k) 2)=(Polynomial.X : K[X]) := by
    simp [column,pack]
  have hz : derivative (column i m Q)=0 := by
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hQ)),
      derivative_C]
  simp only [pulse,Rank.side,map_add,map_sub,map_mul,hX,
    ←dc_axis hi (Or.inl rfl) hx,←dc_axis hi (Or.inr rfl) hy,←dc_slope,h,
    Derivation.leibniz,smul_eq_mul,derivative_mul,hz,along]
  ring

theorem Side.acceleration
    (hx : ∀ F : Form k, dx (m F)=m (pderiv 0 F))
    (hy : ∀ F : Form k, dy (m F)=m (pderiv 1 F))
    (hi : i=2 ∨ i=3) (hQ : degreeOf 2 Q=0) (he : part H 2 1=0)
    (hq : column i m Q≠0) (p : Side m i P Q H V J U) :
    U=2*term m H 0 2*along dx dy V V+term m H 1 1*V+term m H 0 1 := by
  have hd (j l : ℕ) : column i m (part H j l)=term m H j l :=
    column_free i m (part_free ..)
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [←p.value]
  simp only [echo,he,map_add,map_mul,map_zero,map_pow,map_ofNat,hd,
    pulse_along hx hy hi hQ p.slope,p.slope]
  ring


end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
section
variable {dx dy ds dt : Derivation ℤ K K} {e g j l n : K}
variable {a b V W U T M A B E : K[X]}
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
theorem partial_comm [Algebra (Form k) K] [IsFractionRing (Form k) K] {i j : Fin 4}
    (hd : ∀ F : Form k, dx (algebraMap (Form k) K F)=algebraMap (Form k) K (pderiv i F))
    (he : ∀ F : Form k, dy (algebraMap (Form k) K F)=algebraMap (Form k) K (pderiv j F)) :
    Comm dx dy := by
  let μ := algebraMap (Form k) K
  have hf (F : Form k) : dx (dy (μ F))=dy (dx (μ F)) := by
    unfold μ
    rw [hd,he,he,hd,MvPolynomial.pderiv_comm]
  intro u
  obtain ⟨A,B,hB,h⟩ := IsFractionRing.div_surjective (A:=Form k) u
  have hn : μ B≠0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (nonZeroDivisors.ne_zero hB)
  have hh := hf A
  rw [(div_eq_iff hn).mp h] at hh
  simp only [Derivation.leibniz,map_add,smul_eq_mul,hf B] at hh
  apply mul_left_cancel₀ hn
  linear_combination hh

variable [CharP K 2130706433]

private theorem normal_coefficient (hE : E.natDegree=0) (he : E≠0) :
    ∃ e : K, e≠0 ∧ C e*(2*E)=1 := by
  have hn : E.coeff 0≠0 := fun hz => he ((eq_C_of_natDegree_eq_zero hE).trans (by rw [hz,map_zero]))
  refine ⟨(2*E.coeff 0)⁻¹,inv_ne_zero (mul_ne_zero two_ne hn),?_⟩
  rw [show 2*E=C (2*E.coeff 0) by rw [map_mul,map_ofNat,←eq_C_of_natDegree_eq_zero hE],
    ←map_mul,inv_mul_cancel₀ (mul_ne_zero two_ne hn),map_one]

omit [CharP K 2130706433] in
private theorem normal_static (hE : dc ds E=0) (he : C e*(2*E)=1) :
    ds e=0 := by
  have hn : 2*E≠0 := right_ne_zero_of_mul (he.symm ▸ (one_ne_zero : (1:K[X])≠0))
  have h₂ : dc ds (2:K[X])=0 := by rw [show (2:K[X])=1+1 by ring];simp
  have hh := congrArg (dc ds) he
  simp only [Derivation.leibniz,hE,h₂,smul_eq_mul,dc_C,mul_zero,add_zero,zero_add,
    Derivation.map_one_eq_zero] at hh
  exact C_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

theorem raw_integral (h : Axes dx dy ds dt)
    (p : Secant ds a b V W U T M g j) (q : Secant dt a b W V T U M l n)
    (ha : a≠0) (hr : a.natDegree≤2)
    (hV : V.natDegree≤2) (hW : W.natDegree≤2)
    (hi : A.natDegree≤1) (hj : B.natDegree≤3) (hE : E.natDegree=0) (he : E≠0)
    (hsa : dc ds a=0) (hta : dc dt a=0) (hsb : dc ds b=0) (htb : dc dt b=0)
    (hsW : dc ds W=0) (hsT : dc ds T=0)
    (htV : dc dt V=0) (htU : dc dt U=0)
    (hsA : dc ds A=0) (hsB : dc ds B=0) (hsE : dc ds E=0) (htE : dc dt E=0)
    (hV' : U=2*E*along dx dy V V+A*V+B)
    (hW' : T=2*E*along dx dy W W+A*W+B)
    (hT : dc dt W≠0) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (U+T)) :
    ∃ z m : K, Center dx dy ds dt a M V W z m := by
  obtain ⟨e,hne,hh⟩ := normal_coefficient hE he
  have hse := normal_static hsE hh
  have hte := normal_static htE hh
  obtain ⟨z,hz,h₀,hm⟩ := scalar_root p ha
  have hM : M.natDegree≤1 := by rw [h₀,natDegree_C_mul hz,natDegree_pow] at hr;omega
  have hn : T≠0 := by
    intro hx
    have hh' := q.ordinate
    rw [hx,mul_zero,eq_comm,neg_eq_zero] at hh'
    exact mul_ne_zero hm hT hh'
  refine first_integral h p q ha hM hV hW
    ((natDegree_C_mul_le e A).trans hi) ((natDegree_C_mul_le e B).trans hj)
    hsa hta hsb htb hsW hsT htV htU ?_ ?_ hne hse hte ?_ ?_ hn hF hp
  · simp [Derivation.leibniz,dc_C,hse,hsA]
  · simp [Derivation.leibniz,dc_C,hse,hsB]
  · rw [hV'];linear_combination -along dx dy V V*hh
  · rw [hW'];linear_combination -along dx dy W W*hh
end
section
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
theorem flow_center [CharP K 2130706433] {V W J L₁ U T : K[X]}
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hdet : det H≠0) (hQ : Q≠0) (hq : degreeOf 2 Q=0)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (p : Side μ 2 P Q H V J U) (q : Side μ 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H W L₁ T)
    (hf : (V-W).natDegree=2) (hcop : IsCoprime (V-W) (U+T))
    (ha : discQuad H≠0) :
    ∃ (dx dy ds dt : Derivation ℤ K K) (M : K[X]) (z m : K),
      (∀ F : Form k, dx (μ F)=μ (pderiv 0 F)) ∧ (∀ F : Form k, dy (μ F)=μ (pderiv 1 F)) ∧
      (∀ F : Form k, ds (μ F)=μ (pderiv 2 F)) ∧ (∀ F : Form k, dt (μ F)=μ (pderiv 3 F)) ∧
      Center dx dy ds dt (π₃ (discQuad H)) M V W z m ∧ U-T=M*(V-W) := by
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hi₃ := column_injective hi
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ (left_injective hi)).mpr hQ
  have hs' : π₃ (MvPolynomial.map σ Q)≠0 := (map_ne_zero_iff _ hi₃).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ)
  have hfn : V-W≠0 := by intro hz;simp [hz] at hf
  obtain ⟨ds,dt,M,g,j,l,n,hd,ht,hw₀,ht₀,hv₀,hu₀,s,t⟩ :=
    twin_secant h hw he hc hdet hQ hvar hpz hqz σ hσ p q hfn hcop
  have hE := term_cap μ hw (by decide : 7≤1+2*0+3*2)
  have hen : term μ H 0 2≠0 := (map_ne_zero_iff _ hi₃).mpr (part_ne hw hh)
  have ha₀ : π₃ (discQuad H)=term μ H 1 1^2-4*term μ H 0 2*term μ H 2 0 := by
    simp only [term,discQuad,map_mul,map_pow,map_sub,map_ofNat]
  have hz : (term μ H 0 2).natDegree=0 := by
    by_contra hne
    have hE' : (term μ H 0 2).natDegree=1 := by omega
    obtain ⟨hA,hB,hP,hQ',hR⟩ := s.common (dc_right hd _) hE' (dc_right hd _) hw₀ ha₀
      p.trace q.trace p.equation q.equation hcop
    exact primitive (K:=K) hw hh hprime he hc hE' hA hB hP hQ' hR
  have hb₀ : π₃ (discLin H)=2*term μ H 1 1*term μ H 0 1-4*term μ H 0 2*term μ H 1 0 := by
    simp only [term,discLin,map_mul,map_sub,map_ofNat]
  have hc₀ : π₃ (discConst H)=term μ H 0 1^2-4*term μ H 0 2*term μ H 0 0 := by
    simp only [term,discConst,map_mul,map_pow,map_sub,map_ofNat]
  obtain ⟨hA,hB,hP,_,_⟩ := s.small (dc_right hd _) hz hen ha₀ hb₀ hc₀
    p.trace q.trace p.conic p.widthJ q.widthJ p.width q.width hf
  change (term μ H 1 1).natDegree≤1 at hA
  have hr : (π₃ (discQuad H)).natDegree≤2 := by
    rw [ha₀]
    refine (natDegree_sub_le ..).trans (max_le ?_ ((natDegree_mul_le ..).trans ?_))
    · rw [natDegree_pow];omega
    · rw [four_width,hz,zero_add];exact hP
  have hparts (r s : ℕ) : π₂ (part H r s)=π₃ (part H r s) := column_free 2 μ (part_free ..)
  have h₁ : π₂ (discQuad H)=π₃ (discQuad H) := by
    simp only [discQuad,map_sub,map_pow,map_mul,map_ofNat,hparts]
  have h₂ : π₂ (discLin H)=π₃ (discLin H) := by
    simp only [discLin,map_sub,map_mul,map_ofNat,hparts]
  obtain ⟨dx,hx⟩ := extend_axis (k:=k) (K:=K) 0
  obtain ⟨dy,hy⟩ := extend_axis (k:=k) (K:=K) 1
  have haxes : Axes dx dy ds dt :=
    ⟨partial_comm hx hy,partial_comm hd hx,partial_comm hd hy,partial_comm ht hx,partial_comm ht hy⟩
  have hσq : degreeOf 2 (MvPolynomial.map σ Q)=0 := (mapped_width σ 2 Q).trans hq
  obtain ⟨z,m,hc'⟩ := raw_integral haxes s t ((map_ne_zero_iff _ hi₃).mpr ha) hr
    p.width q.width hA hB hz hen (dc_right hd _) (by rw [←h₁,dc_cross ht])
    (dc_right hd _) (by rw [←h₂,dc_cross ht]) hw₀ ht₀ hv₀ hu₀
    (dc_right hd _) (dc_right hd _) (dc_right hd _) (dc_free ht (.inr rfl) (part_free ..))
    (p.acceleration hx hy (.inl rfl) hq he hq') (q.acceleration hx hy (.inr rfl) hσq he hs')
    (diff_last σ hi ht hvar hpz hqz q.slope) hf hcop
  exact ⟨dx,dy,ds,dt,M,z,m,hx,hy,hd,ht,hc',s.left⟩
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial
section
variable {K : Type} [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {A B D E H : K[X]} {x l t : RatFunc K} {F : Polynomial (RatFunc K)} {n k : ℕ}
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 15500
structure RatioAt (F : Polynomial (RatFunc K)) (n k : ℕ) (x : RatFunc K) : Prop where
  moves : ¬IsAlgebraic K x
  nonzero : F.coeff k≠0
  equation : F.coeff n+x*F.coeff k=0

theorem RatioAt.ne (h : RatioAt F n k x) : F≠0 := by
  intro e;exact h.nonzero (by rw [e,coeff_zero])

theorem RatioAt.avoid [IsAlgClosed K] (h : RatioAt F n k x) (hh : H≠0) : ¬F∣μ H := by
  rintro ⟨G,hG⟩
  obtain ⟨U,z,_,hz,he⟩ := divide_constant cc hh hG.symm
  have hn := h.nonzero
  have hv := h.equation
  rw [he,coeff_mul_C,coeff_map] at hn
  rw [he,coeff_mul_C,coeff_mul_C,coeff_map,coeff_map,←mul_assoc,←add_mul] at hv
  have hs := (mul_eq_zero.mp hv).resolve_right hz
  apply h.moves
  have hex : x=cc (-(U.coeff n)/U.coeff k) := by
    rw [map_div₀,map_neg,eq_div_iff (left_ne_zero_of_mul hn)]
    exact eq_neg_of_add_eq_zero_right hs
  rw [hex,←RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

theorem RatioAt.param [IsAlgClosed K] (h : RatioAt F n k x) (ht : t≠0) (hh : H≠0)
    (hp : μ A*C l-μ D=F*(μ H*C t)) : ¬IsAlgebraic K l := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨u,hu⟩
  have he : μ (A*C u-D)=F*(μ H*C t) := by
    rw [map_sub,map_mul,show μ (C u)=C (cc u) from map_C ..,←hu,hp]
  have hn : A*C u-D≠0 := by
    intro e
    have hh' := (map_ne_zero_iff μ (map_injective cc (cc).injective)).mpr hh
    exact (mul_ne_zero h.ne (mul_ne_zero hh' (C_ne_zero.mpr ht))) (he.symm.trans (by rw [e,map_zero]))
  exact h.avoid hn ⟨_,he⟩

theorem align {u : RatFunc K} (hl : ¬IsAlgebraic K l)
    (hp : μ A*C l-μ D=μ H*C u) : Linked A H ∧ Linked D H := by
  have he (j : ℕ) : cc (A.coeff j)*l-cc (D.coeff j)=cc (H.coeff j)*u := by
    simpa only [coeff_sub,coeff_mul_C,coe_mapRingHom,coeff_map] using
      congrArg (fun p : Polynomial (RatFunc K) => p.coeff j) hp
  have hr (i j : ℕ) : A.coeff i*H.coeff j=A.coeff j*H.coeff i ∧
        D.coeff i*H.coeff j=D.coeff j*H.coeff i := by
    have hs : cc (A.coeff i*H.coeff j-A.coeff j*H.coeff i)*l=
        cc (D.coeff i*H.coeff j-D.coeff j*H.coeff i) := by
      simp only [map_sub,map_mul]
      linear_combination cc (H.coeff j)*he i-cc (H.coeff i)*he j
    exact ⟨sub_eq_zero.mp (separate hl hs).1,sub_eq_zero.mp (separate hl hs).2⟩
  exact ⟨fun i j => (hr i j).1,fun i j => (hr i j).2⟩

theorem RatioAt.independent [IsAlgClosed K] (h : RatioAt F n k x)
    (ha : A≠0) (hb : B≠0) (hh : H≠0)
    (hl : ¬IsAlgebraic K l) (hp : μ A*C l-μ D=μ H*C t)
    (hd : F∣μ B*C l⁻¹-μ D) : ¬Linked A B := by
  intro hpar
  obtain ⟨h₁,h₂⟩ := align hl hp
  obtain ⟨r,hr⟩ := h₁.scale hh
  obtain ⟨s,hs⟩ := h₂.scale hh
  obtain ⟨b,hb'⟩ := (linked_flip.mp hpar).scale ha
  have hm (z : K) : μ (C z)=C (cc z) := map_C ..
  let y := cc b*cc r*l⁻¹-cc s
  have hy : y≠0 := by
    intro e
    have h₀ : cc s*l=cc (b*r) := by
      have hln : l≠0 := fun hz => hl (by rw [hz];exact isAlgebraic_zero)
      change cc b*cc r*l⁻¹-cc s=0 at e
      rw [←sub_eq_zero.mp e,mul_assoc,inv_mul_cancel₀ hln,mul_one,map_mul]
    obtain ⟨_,h₃⟩ := separate hl h₀
    apply hb
    rw [hb',hr,←mul_assoc,←map_mul,h₃,map_zero,zero_mul]
  have he : μ B*C l⁻¹-μ D=μ H*C y := by
    rw [hb',hr,hs,map_mul,map_mul,map_mul,hm,hm,hm]
    unfold y
    rw [map_sub,map_mul,map_mul]
    ring
  rw [he] at hd
  apply h.avoid hh
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hy)).dvd_mul_right.mp hd

end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15500
theorem fixed_cancel [IsAlgClosed K] (ha : A≠0) (hh : H≠0)
    (hl : ¬IsAlgebraic K l) (hp : μ A*C l-μ D=F*(μ H*C t)) :
    ∃ A B : K[X], F*C t=μ A*C l-μ B := by
  classical
  obtain ⟨U,V,hU,hV,hr⟩ := extract_gcd A D
  let d := gcd A D
  change A=d*U at hU
  change D=d*V at hV
  have h₁ : μ H ∣ μ d*(μ U*C l-μ V) := by
    refine ⟨F*C t,?_⟩
    rw [hU,hV,map_mul,map_mul] at hp
    linear_combination hp
  have hd : H∣d := (map_dvd_map' cc).mp
    ((moving_prime hl (gcd_isUnit_iff_isRelPrime.mp hr) hh).symm.dvd_of_dvd_mul_right h₁)
  obtain ⟨R,hR⟩ := hd
  refine ⟨R*U,R*V,?_⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff μ (map_injective cc (cc).injective)).mpr hh)
  rw [hU,hV,hR,map_mul,map_mul,map_mul,map_mul] at hp
  rw [map_mul,map_mul]
  linear_combination -hp

private def read_pair (A : K[X]) (n k : ℕ) := C (A.coeff n)+C (A.coeff k)*Polynomial.X

private theorem read_pair_degree (A : K[X]) (n k : ℕ) : (read_pair A n k).natDegree≤1 := by
  refine (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))

private theorem read_at (A : K[X]) (n k : ℕ) (x : RatFunc K) :
    (μ (read_pair A n k)).eval x=cc (A.coeff n)+cc (A.coeff k)*x := by
  simp [read_pair]

theorem RatioAt.line (h : RatioAt F n k x) (ht : t≠0) (hp : F*C t=μ A*C l-μ B) :
    ∃ E Y₁ : K[X], E.natDegree≤1 ∧ Y₁.natDegree≤1 ∧
      (μ E).eval x≠0 ∧ l*(μ E).eval x=(μ Y₁).eval x := by
  have he (j : ℕ) : F.coeff j*t=cc (A.coeff j)*l-cc (B.coeff j) := by
    simpa only [coeff_sub,coeff_mul_C,coe_mapRingHom,coeff_map] using
      congrArg (fun p : Polynomial (RatFunc K) => p.coeff j) hp
  have hf : l*(μ (read_pair A n k)).eval x=(μ (read_pair B n k)).eval x := by
    rw [read_at,read_at]
    linear_combination t*h.equation-he n-x*he k
  refine ⟨_,_,read_pair_degree A n k,read_pair_degree B n k,?_,hf⟩
  intro hz
  have hy : (μ (read_pair B n k)).eval x=0 := by rw [←hf,hz,mul_zero]
  have hzero (D : K[X]) (hd : (μ (read_pair D n k)).eval x=0) : D.coeff k=0 := by
    rw [read_at] at hd
    have h₀ : cc (D.coeff k)*x=cc (-(D.coeff n)) := by
      rw [map_neg];exact eq_neg_of_add_eq_zero_right hd
    exact (separate h.moves h₀).1
  apply mul_ne_zero h.nonzero ht
  rw [he,hzero A hz,hzero B hy,map_zero,zero_mul,sub_zero]

end
end
section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {A B D E H a b c r T W : K[X]} {x l t : RatFunc K}
variable {F P Q V U : Polynomial (RatFunc K)} {n k : ℕ}
set_option maxHeartbeats 1650000
set_option maxRecDepth 15500
private theorem product_ratio {L : Type} [Field L] {P Q A B F R S : L[X]} (hf : F≠0)
    (hp : P-A=F*S) (hs : P+Q-(A+B)=R*F) (hd : P*Q=A*B) :
    S*(P-B)=R*P ∧ F∣Q-B := by
  constructor
  · apply mul_left_cancel₀ hf
    linear_combination -(P-B)*hp+P*hs-hd
  exact ⟨R-S,by linear_combination hs-hp⟩

theorem RatioAt.mirror (hf : RatioAt F n k x)
    (ha : A≠0) (hb : B≠0) (hc : H≠0)
    (hl : l≠0) (hp : P=μ A*C l) (hq : Q=μ B*C l⁻¹)
    (hs : P+Q-(μ D+μ E)=μ H*F) (hd : P*Q=μ D*μ E)
    (hdiv : F∣P-μ D) :
    ¬Linked A B ∧ ¬IsAlgebraic K l ∧ ∃ Y₁ Z₀ : K[X], Y₁.natDegree≤1 ∧ Z₀.natDegree≤1 ∧
      (μ Y₁).eval x≠0 ∧ l*(μ Y₁).eval x=(μ Z₀).eval x := by
  obtain ⟨S,hS⟩ := hdiv
  obtain ⟨hs₀,hs₁⟩ := product_ratio hf.ne hS hs hd
  have he : S*((P-μ E)*C l⁻¹)=μ (H*A) := by
    rw [←mul_assoc,hs₀,hp,map_mul,mul_assoc,mul_assoc,←map_mul,mul_inv_cancel₀ hl,map_one,mul_one]
  obtain ⟨R,Y₁,t,hr,hy,ht,_,hr₀,hy₀⟩ := fixed_factors cc (mul_ne_zero hc ha) he
  change S=μ R*C t at hr₀
  change (P-μ E)*C l⁻¹=μ Y₁*C t⁻¹ at hy₀
  have hy' : μ A*C l-μ E=μ Y₁*C (t⁻¹*l) := by
    rw [←hp,map_mul,←mul_assoc,←hy₀,mul_assoc,←map_mul,inv_mul_cancel₀ hl,map_one,mul_one]
  rw [hp,hr₀] at hS
  rw [hq] at hs₁
  have hl' := hf.param ht hr hS
  obtain ⟨C₁,C₂,he'⟩ := fixed_cancel ha hr hl' hS
  exact ⟨hf.independent ha hb hy hl' hy' hs₁,hl',hf.line ht he'⟩

theorem arc_image [CharP K 2130706433] (hf : RatioAt (V-μ W) n k x)
    (ha : a≠0) (hd : b^2-4*a*c≠0) (hr : r^2=a)
    (h₁ : U^2=μ a*V^2+μ b*V+μ c) (h₂ : T^2=a*W^2+b*W+c)
    (hdiv : V-μ W∣U-μ T) :
    ∃ (A B Y₁ Z₀ : K[X]) (l : RatFunc K),
      ¬Linked A B ∧ ¬IsAlgebraic K l ∧
      4*μ a*V+2*μ b=μ A*C l+μ B*C l⁻¹ ∧ Y₁.natDegree≤1 ∧ Z₀.natDegree≤1 ∧
      (μ Y₁).eval x≠0 ∧ l*(μ Y₁).eval x=(μ Z₀).eval x := by
  let P := 2*μ a*V+μ b+2*μ r*U
  let Q := 2*μ a*V+μ b-2*μ r*U
  let D := 2*a*W+b+2*r*T
  let E := 2*a*W+b-2*r*T
  have hn : P*Q=μ (b^2-4*a*c) := by
    rw [map_sub,map_mul,map_mul,map_pow,map_ofNat]
    exact norm_identity h₁ (show (μ r)^2=μ a by rw [←map_pow,hr])
  obtain ⟨A,B,l,hA,hB,hl,_,hP,hQ⟩ := fixed_factors cc hd hn
  have hs : P+Q-(μ D+μ E)=μ (4*a)*(V-μ W) := by
    simp only [P,Q,D,E,map_add,map_sub,map_mul,map_ofNat]
    ring
  have ht : P*Q=μ D*μ E := by rw [hn,←map_mul,norm_identity h₂ hr]
  have hv : V-μ W∣P-μ D := by
    obtain ⟨M,hM⟩ := hdiv
    refine ⟨2*μ a+2*μ r*M,?_⟩
    simp only [P,D,map_mul,map_add,map_ofNat]
    linear_combination 2*μ r*hM
  obtain ⟨hab,hl',Y₁,Z₀,hy,hz,hy',he⟩ := hf.mirror hA hB (mul_ne_zero four_poly ha) hl hP hQ hs ht hv
  refine ⟨A,B,Y₁,Z₀,l,hab,hl',?_,hy,hz,hy',he⟩
  change _=A.map cc*C l+B.map cc*C l⁻¹
  rw [←hP,←hQ]
  unfold P Q
  ring

end
end
section
open Polynomial FormalFlow Arrow
section
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {F G L : (Form k)[X]} {m : Form k →+* K} {n t : ℕ}
variable {P Q R S : Form k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15500
structure Apart (F G : (Form k)[X]) : Prop where
  degree : F.natDegree=2
  coprime : ∀ (K : Type) [Field K] (m : Form k →+* K), Function.Injective m →
    IsCoprime (F.map m) (G.map m)

theorem Apart.flip (h : Apart F G) : Apart (-F) G := by
  refine ⟨by rw [natDegree_neg,h.degree],?_⟩
  intro K _ m hi
  rw [Polynomial.map_neg]
  exact (h.coprime K m hi).neg_left

theorem Apart.no (h : Apart F G) : F.coeff 2≠0 := by
  rw [←h.degree,coeff_natDegree,ne_eq,leadingCoeff_eq_zero]
  intro e
  have := h.degree;rw [e,natDegree_zero] at this;contradiction

theorem Apart.right (h : Apart F G) : G≠0 := by
  intro e
  let E := FractionRing (Form k)
  let ν := algebraMap (Form k) E
  have hi : Function.Injective ν := IsFractionRing.injective ..
  have hc := h.coprime E ν hi
  rw [e,Polynomial.map_zero] at hc
  have ht := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd (dvd_zero _))
  rw [natDegree_map_eq_of_injective hi,h.degree] at ht
  contradiction

theorem apart_of_failed (hf : F.natDegree≤2) (h : ¬StrongCut F G) : Apart F G := by
  by_contra hn'
  apply h
  intro L _ φ hφ x hn he hg
  by_contra hno
  obtain ⟨hd,hc⟩ := no_cut hn (natDegree_map_le.trans hf) he hg hno
  rw [natDegree_map_eq_of_injective hφ] at hd
  apply hn'
  refine ⟨hd,?_⟩
  let E := FractionRing (Form k)
  let ν := algebraMap (Form k) E
  let ψ : E →+* L := IsFractionRing.lift hφ
  have hψ : ψ.comp ν=φ := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hφ a)
  rw [←hψ,←Polynomial.map_map,←Polynomial.map_map] at hc
  have h₀ : IsCoprime (F.map ν) (G.map ν) := by
    apply IsRelPrime.isCoprime
    intro P hp hq
    exact (Polynomial.isUnit_map ψ).mp (hc.isUnit_of_dvd' ((mapRingHom ψ).map_dvd hp)
      ((mapRingHom ψ).map_dvd hq))
  intro K _ m hi
  let ι : E →+* K := IsFractionRing.lift hi
  have hm : ι.comp ν=m := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hi a)
  rw [←hm,←Polynomial.map_map,←Polynomial.map_map]
  exact h₀.map (mapRingHom ι)

theorem apart_physical (σ : k →+* k) (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0)
    (h : ¬StrongCut (physicalF σ P Q) G) : Apart (physicalF σ P Q) G := by
  apply apart_of_failed _ h
  let E := FractionRing (Form k)
  let m := algebraMap (Form k) E
  have hm : Function.Injective m := IsFractionRing.injective ..
  have hd (i : Fin 4) (R : Form k) : (pack i R).natDegree≤degreeOf 2 R := by
    rw [←column_width hm]
    exact column_bound ..
  have hr : degreeOf 2 (MvPolynomial.map σ P)≤2 := (Vertical.mapped_width σ 2 P).le.trans hp
  have hs : degreeOf 2 (MvPolynomial.map σ Q)=0 := (Vertical.mapped_width σ 2 Q).trans hq
  apply (natDegree_sub_le ..).trans
  refine max_le ((natDegree_mul_le ..).trans ((Nat.add_le_add (hd ..) (hd ..)).trans ?_))
    ((natDegree_mul_le ..).trans ((Nat.add_le_add (hd ..) (hd ..)).trans ?_)) <;> omega

structure View (F L : (Form k)[X]) (n t : ℕ) : Prop where
  irreducible : Irreducible L
  linear : L.natDegree=1
  denom : F.coeff t≠0
  cross : F.coeff n*(pair L).2+F.coeff t*(pair L).1=0

theorem view_make {A B : Form k} (hb : B≠0) (hr : IsRelPrime A B)
    (h₀ : F.coeff t≠0) (hc : F.coeff n*B+F.coeff t*A=0) :
    ∃ L, View F L n t ∧ pair L=(A,B) := by
  let L := C B*Polynomial.X+C (-A)
  have he : pair L=(A,B) := by simp [pair,L,coeff_C]
  refine ⟨L,⟨irreducible_C_mul_X_add_C hb hr.symm.neg_right,
    by rw [show L=C B*Polynomial.X+C (-A) from rfl,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul hb,natDegree_X,natDegree_C];decide),natDegree_C_mul hb,natDegree_X],h₀,by rw [he];exact hc⟩,he⟩

theorem View.flip (h : View F L n t) : View (-F) L n t := by
  refine ⟨h.irreducible,h.linear,by rw [coeff_neg];exact neg_ne_zero.mpr h.denom,?_⟩
  rw [coeff_neg,coeff_neg,neg_mul,neg_mul,←neg_add,h.cross,neg_zero]

theorem View.target (h : View F L n t) (hm : Function.Injective m) (i : Fin 4) :
    retrace m i (pair L).2≠0 := by
  apply (map_ne_zero_iff _ (retrace_injective hm i)).mpr
  change L.coeff 1≠0
  rw [←h.linear,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h.irreducible.ne_zero

theorem View.ratio (h : View F L n t) (hm : Function.Injective m) {i : Fin 4}
    (hx : ¬IsAlgebraic K (rootAt m i L))
    {D V : Polynomial (RatFunc K)} (hd : IsUnit D)
    (he : F.map (retrace m i)=D*V) : RatioAt V n t (rootAt m i L) := by
  let f := retrace m i
  have hd' := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hd)
  have hn : D.coeff 0≠0 := C_ne_zero.mp (hd' ▸ hd.ne_zero)
  have hv (j : ℕ) : f (F.coeff j)=D.coeff 0*V.coeff j := by
    rw [←coeff_map];unfold f;rw [he,hd',coeff_C_mul,coeff_C_zero]
  have h₁ := (map_ne_zero_iff _ (retrace_injective hm i)).mpr h.denom
  rw [hv] at h₁
  refine ⟨hx,right_ne_zero_of_mul h₁,?_⟩
  have hc := congrArg f h.cross
  rw [map_add,map_mul,map_mul,hv,hv,map_zero f] at hc
  change V.coeff n+f (pair L).1/f (pair L).2*V.coeff t=0
  rw [div_mul_eq_mul_div,add_comm,add_eq_zero_iff_eq_neg,div_eq_iff (h.target hm i)]
  apply mul_left_cancel₀ hn
  linear_combination hc

end
section
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k} {L : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {n t : ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 15500
private theorem conjugate_division {D V W U T a b c : K[X]}
    (h : IsCoprime (D*(V-W)) (D^2*(U+T)))
    (hp : U^2=a*V^2+b*V+c) (hq : T^2=a*W^2+b*W+c) :
    V-W∣U-T := by
  apply h.of_mul_left_right.of_mul_right_right.dvd_of_dvd_mul_right
  refine ⟨a*(V+W)+b,?_⟩
  linear_combination hp-hq

variable [Infinite k] [CharP k 2130706433] [CharP K 2130706433] [IsAlgClosed K]

theorem arc_axis (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j=2 ∨ j=3) (hji : j≠i)
    (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H≠0)
    (hd : det H≠0) {r : K[X]} (hr : r^2=column 3 m (discQuad H))
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hq : degreeOf 2 Q=0) (hs : degreeOf 2 S=0)
    (hp : degreeOf 2 P≤2) (hr' : degreeOf 2 R≤2) (hQ : Q≠0) (hS : S≠0)
    (hspace : three_space m i P Q)
    (hL : View (edge i j P Q R S) L n t)
    (hcut : Apart (edge i j P Q R S) (traceSum i j P Q R S H)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let f := retrace m i
  let x := rootAt m i L
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  have hfi := retrace_injective hm i
  have hn := hL.target hm i
  by_cases hx : IsAlgebraic K x
  · exact fixed_row hm hL.irreducible hL.linear hn hx
  have hnQ : column i f Q≠0 := (map_ne_zero_iff _ (injective_axis hfi hi)).mpr hQ
  have hnS : column j f S≠0 := (map_ne_zero_iff _ (injective_axis hfi hj)).mpr hS
  have hmS : column j m S≠0 := (map_ne_zero_iff _ (injective_axis hm hj)).mpr hS
  obtain ⟨V,J,U,p⟩ := solve f i h hw he hc hp hq hnQ
  obtain ⟨W,M,T,q⟩ := solve m j h' hw he hc hr' hs hmS
  obtain ⟨hF,hG⟩ := clear_axis hi hji p q
  have hcop := hcut.coprime _ f hfi
  rw [hF,hG] at hcop
  have hrat := hL.ratio hm hx ((unit_axis hnQ hq).mul (unit_axis hnS hs)) hF
  obtain ⟨e₁,e₂,e₃,e₄⟩ := mapped_disc (H:=H) m hi hji
  have hd' := (map_ne_zero_iff _ (column_injective hm)).mpr hd
  rw [det,map_sub,map_pow,map_mul,map_mul,map_ofNat] at hd'
  have hcon := p.conic
  unfold f at hcon
  rw [e₁,e₂,e₃] at hcon
  have ht := congrArg μ q.conic
  rw [map_pow,map_add,map_add,map_mul,map_mul,map_pow] at ht
  have hdiv := conjugate_division hcop hcon ht
  have hn' := (map_ne_zero_iff _ (column_injective hm)).mpr ha
  obtain ⟨A,B,E,F,l,hab,hl,hv,hE,hF',hE',he'⟩ := arc_image hrat hn' hd' hr hcon q.conic hdiv
  exact project hm hi hL.irreducible hL.linear hn hspace hq hnQ p.slope hn' hab hl hv hE hF' hE' he'

end
end
section
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [Infinite k] [CharP k 2130706433]
variable {P Q R S A B : Form k} {L F G : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {m : Form k →+* K} {n t : ℕ}
set_option maxHeartbeats 1650000
set_option maxRecDepth 16500
theorem apart_det (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hcut : Apart (physicalF σ P Q) (physicalG σ P Q H)) : det H≠0 := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  by_cases hz : echo H P Q≠0
  · exact disc_ne h hw hh hprime he hc hQ hq hz
  by_cases hy : echo H R S≠0
  · exact disc_ne h' hw hh hprime he hc hS hs hy
  exact (hcut.right (show traceSum 2 3 P Q R S H=0 by
    simp [traceSum,not_ne_iff.mp hz,not_ne_iff.mp hy])).elim

theorem arc_rows [CharP K 2130706433] [IsAlgClosed K] (hm : Function.Injective m)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hspace : three_space m 2 P Q)
    (hspace' : three_space m 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q))
    (hcut : Apart (physicalF σ P Q) (physicalG σ P Q H))
    (hB : B≠0) (hrp : IsRelPrime A B) (ht : (physicalF σ P Q).coeff t≠0)
    (hcross : (physicalF σ P Q).coeff n*B+(physicalF σ P Q).coeff t*A=0) :
    RowStable m 2 A B ∧ RowStable m 3 A B := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hd := apart_det h hw hh hprime he hc hq hQ σ hσ has hcut
  obtain ⟨r,hr₀⟩ := square_at hm h hw he hc hQ hq hvar
  obtain ⟨L,hL,hpL⟩ := view_make hB hrp ht hcross
  change RowStable m 2 (A,B).1 (A,B).2 ∧ RowStable m 3 (A,B).1 (A,B).2
  rw [←hpL]
  constructor
  · exact arc_axis hm (.inl rfl) (.inr rfl) Dp hw he hc ha hd hr₀ h h' hq hs hp hr hQ hS
      hspace hL hcut
  have hF : edge 3 2 R S P Q= -physicalF σ P Q := neg_sub .. |>.symm
  have hG : traceSum 3 2 R S P Q H=physicalG σ P Q H := add_comm ..
  apply arc_axis hm (.inr rfl) (.inl rfl) Dp hw he hc ha hd hr₀ h' h hs hq hr hp hS hQ
    hspace' (n:=n) (t:=t)
  · rw [hF];exact hL.flip
  · rw [hF,hG];exact hcut.flip


end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem regular_degree {F G : K[X]} (hn : F≠0)
    (h : F.natDegree=0) (he : (F*G).natDegree=2) : G.natDegree=2 := by
  have hg : G≠0 := fun hz => by simp [hz] at he
  rw [natDegree_mul hn hg,h,zero_add] at he
  exact he

theorem physical_center [CharP K 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (ha : discQuad H≠0)
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    ∃ (dx dy ds dt : Derivation ℤ K K) (V J U W L₁ T M : K[X]) (z m : K),
      (∀ F : Form k, dx (μ F)=μ (pderiv 0 F)) ∧ (∀ F : Form k, dy (μ F)=μ (pderiv 1 F)) ∧
      (∀ F : Form k, ds (μ F)=μ (pderiv 2 F)) ∧ (∀ F : Form k, dt (μ F)=μ (pderiv 3 F)) ∧
      Side μ 2 P Q H V J U ∧ Side μ 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H W L₁ T ∧
      (V-W).natDegree=2 ∧ IsCoprime (V-W) (U+T) ∧
      Center dx dy ds dt (π₃ (discQuad H)) M V W z m ∧ U-T=M*(V-W) ∧
      (((physicalF σ P Q).map μ).derivative.eval m=0) := by
  have hsep := apart_physical σ hp hq hcut
  have hdet := apart_det h hw hh hprime he hc hq hQ σ hσ has hsep
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ (left_injective hi)).mpr hQ
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hs' : π₃ S≠0 := (map_ne_zero_iff _ (column_injective hi)).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ)
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  obtain ⟨V,J,U,p⟩ := solve μ 2 h hw he hc hp hq hq'
  obtain ⟨W,L₁,T,q⟩ := solve μ 3 h' hw he hc hr hs hs'
  let D := π₂ Q*π₃ S
  have hD : D.natDegree=0 := Nat.eq_zero_of_le_zero ((natDegree_mul_le ..).trans
    ((Nat.add_le_add (column_bound μ 2 Q) (column_bound μ 3 S)).trans (by rw [hq,hs])))
  have hDn : D≠0 := mul_ne_zero hq' hs'
  obtain ⟨hF,hG⟩ := link p q (RingHom.id K) (m:=μ) rfl
  simp only [Polynomial.map_id] at hF hG
  change (physicalF σ P Q).map μ=D*(V-W) at hF
  change (physicalG σ P Q H).map μ=D^2*(U+T) at hG
  have hdeg : (V-W).natDegree=2 := regular_degree hDn hD
    (hF ▸ (Polynomial.natDegree_map_eq_of_injective hi _).trans hsep.degree)
  have hcop := hsep.coprime K μ hi
  rw [hF,hG] at hcop
  have hc' := hcop.of_mul_left_right.of_mul_right_right
  obtain ⟨dx,dy,ds,dt,M,z,m,hx,hy,hds,hdt,hh',hM⟩ := flow_center h hw hh hprime he hc hdet
    hQ hq hvar hpz hqz σ hσ p q hdeg hc' ha
  refine ⟨dx,dy,ds,dt,V,J,U,W,L₁,T,M,z,m,hx,hy,hds,hdt,p,q,hdeg,hc',hh',hM,?_⟩
  rw [hF,eq_C_of_natDegree_eq_zero hD,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_mul,hh'.contact,mul_zero]

theorem fixed_slope {F : (Form k)[X]} {i : Fin 4} {d : Derivation ℤ K K} {m : K}
    (hF : F.natDegree=2) (hd : ∀ F : Form k, d (μ F)=μ (pderiv i F))
    (hm : d m=0) (h : (F.map μ).derivative.eval m=0) :
    pderiv i (F.coeff 1)*F.coeff 2=F.coeff 1*pderiv i (F.coeff 2) := by
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hp : F.map μ=C (μ (F.coeff 2))*Polynomial.X^2+
      C (μ (F.coeff 1))*Polynomial.X+C (μ (F.coeff 0)) := by
    have hn : (F.map μ).natDegree=2 := (Polynomial.natDegree_map_eq_of_injective hi _).trans hF
    have hh := as_sum_range_C_mul_X_pow' (F.map μ) (show (F.map μ).natDegree<3 by omega)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,coeff_map] at hh
    exact hh.trans (by ring)
  rw [hp] at h
  simp only [pow_two,derivative_mul,derivative_C,derivative_X,map_add,eval_add,eval_mul,
    eval_C,eval_X,eval_one,eval_zero,zero_mul,one_mul,mul_one,add_zero,zero_add] at h
  have hh := congrArg d h
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hm,hd,map_zero] at hh
  apply hi
  rw [map_mul,map_mul]
  linear_combination μ (F.coeff 2)*hh-μ (pderiv i (F.coeff 2))*h

theorem physical_fixed
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (ha : discQuad H≠0)
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H))
    (i : Fin 4) (hi : i=2 ∨ i=3) :
    pderiv i ((physicalF σ P Q).coeff 1)*(physicalF σ P Q).coeff 2=
      (physicalF σ P Q).coeff 1*pderiv i ((physicalF σ P Q).coeff 2) := by
  let L := FractionRing (Form k)
  have hj : Function.Injective (algebraMap (Form k) L) := IsFractionRing.injective ..
  have : CharP L 2130706433 := charP_of_injective_ringHom
    (show Function.Injective ((algebraMap (Form k) L).comp MvPolynomial.C) from
      hj.comp (MvPolynomial.C_injective _ _)) _
  obtain ⟨_,_,ds,dt,_,_,_,_,_,_,_,_,_,_,_,hs,ht,_,_,_,_,p,_,heval⟩ :=
    physical_center (K:=L) h hw hh hprime he hc hQ hq hp hvar hpz hqz σ hσ has ha hcut
  have hF := (apart_physical σ hp hq hcut).degree
  rcases hi with rfl|rfl
  · exact fixed_slope hF hs p.staticS heval
  · exact fixed_slope hF ht p.staticT heval
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q A B D : Form k} {n t : ℕ}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16500
private theorem reduce_width (hd : D≠0) {i : Fin 4} {w : ℕ}
    (h : degreeOf i (D*A)≤w) : degreeOf i A≤w := by
  by_cases hz : A=0
  · simp [hz]
  rw [MvPolynomial.degreeOf_mul_eq hd hz] at h;omega

theorem arc_sized (σ : k →+* k) (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (hd : D≠0) (hc : (physicalF σ P Q).coeff n=D*A) : First.Sized 170 359 359 A := by
  refine ⟨reduce_width hd ?_,reduce_width hd ?_,reduce_width hd ?_⟩
  · rw [←hc];exact raw_across σ py qy pz qz 1 Dp n
  · rw [←hc];exact raw_across σ py qy pz qz 2 Dp n
  rw [←hc];exact raw_across σ py qy pz qz 3 Dp n


end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option Elab.async false
set_option linter.all false
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1000000
abbrev Poly (k : Type) [Field k] := MvPolynomial (Fin 4) (Polynomial k)
abbrev Index := (ℕ×ℕ)×ℕ×ℕ
def box (D B L : ℕ) : Finset Index :=
  (((range (D+1)) ×ˢ (range (B+1))).filter fun p => p.1+p.2≤D) ×ˢ
    (range (L+1) ×ˢ range (L+1))
abbrev Col (D B L : ℕ) := ↥(box D B L)
def wt (B : ℕ) (u : Index) := u.1.1 + min u.1.1 (B-u.1.2)
def mon (u : Index) : Poly k := «X» 0^u.1.1 * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2
def pack {D B L : ℕ} (f : Col D B L→Polynomial k) :=
  ∑ e, C (f e) * mon e.val
def tube (α r : k) : Poly k →+* Poly k :=
  eval₂Hom C ![C (Polynomial.C r) + C (Polynomial.X-Polynomial.C α) * «X» 1 +
    C (Polynomial.X-Polynomial.C α)^2 * «X» 0,«X» 1,«X» 2,«X» 3]

theorem mem_box {D B L : ℕ} {u : Index} :
    u ∈ box D B L ↔ u.1.1 + u.1.2 ≤ D ∧ u.1.2 ≤ B ∧ u.2.1 ≤ L ∧ u.2.2 ≤ L := by
  simp only [box,mem_product,mem_filter,mem_range]
  omega

end
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def base (k : Type) [Field k] : Polynomial k →+* Four k :=
  Polynomial.eval₂RingHom C («X» 0)

def embed (k : Type) [Field k] : Four k →+* Poly k :=
  eval₂Hom (C.comp pc) ![C px,«X» 0,«X» 2,«X» 3]

def forward (k : Type) [Field k] : Poly k →+* Polynomial (Four k) :=
  eval₂Hom (Polynomial.C.comp (base k)) ![pc («X» 1),px,pc («X» 2),pc («X» 3)]

def backward (k : Type) [Field k] : Polynomial (Four k) →+* Poly k :=
  Polynomial.eval₂RingHom (embed k) («X» 1)

theorem embed_base (a : Polynomial k) : embed k (base k a)=C a := by
  have he : (embed k).comp (base k)=C := by
    apply Polynomial.ringHom_ext
    · intro r; simp [embed,base]
    simp [embed,base]
  exact DFunLike.congr_fun he a

theorem forward_embed (A : Four k) : forward k (embed k A) = pc A := by
  have he : (forward k).comp (embed k)=pc := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [forward,embed,base]
    intro i;fin_cases i <;> simp [forward,embed,base]
  exact DFunLike.congr_fun he A

def velocity (k : Type) [Field k] : Poly k ≃+* Polynomial (Four k) where
  __ := forward k
  invFun := backward k
  left_inv := by
    have he : (backward k).comp (forward k)=RingHom.id (Poly k) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [forward,backward,embed_base]
      intro i;fin_cases i <;> simp [forward,backward,embed]
    exact fun z => DFunLike.congr_fun he z
  right_inv := by
    have he : (forward k).comp (backward k)=RingHom.id (Polynomial (Four k)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp [backward,forward_embed]
      simp [forward,backward]
    exact fun z => DFunLike.congr_fun he z

theorem velocity_C (a : Polynomial k) : velocity k (C a) = pc (base k a) := by
  change forward k _=_
  simp [forward]

theorem velocity_X (i : Fin 4) :
    velocity k («X» i) = ![pc («X» 1),px,pc («X» 2),pc («X» 3)] i := by
  change forward k _=_
  rw [forward,eval₂Hom_X']

theorem from_C (A : Four k) : (velocity k).symm (pc A)=embed k A := by
  change backward k _=_
  simp [backward]

theorem from_X : (velocity k).symm px = «X» 1 := by
  change backward k _=_
  simp [backward]

def law (A B : Four k) : Poly k := (velocity k).symm (pc B*px-pc A)

theorem law_eq (A B : Four k) : law A B=embed k B*«X» 1-embed k A := by
  rw [law,map_sub,map_mul,from_X,from_C,from_C]

theorem law_ne {A B : Four k} (hB : B≠0) : law A B≠0 := by
  intro h
  have he := congrArg (fun p => (velocity k p).coeff 1) h
  simpa [law,hB] using he

theorem eval_embed (g v : Polynomial k) (s t : k) (A : Four k) :
    eval ![g,v,pc s,pc t] (embed k A)=applyTo g s t A := by
  have he : (eval ![g,v,pc s,pc t]).comp (embed k)=applyTo g s t := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [embed,applyTo]
    intro i;fin_cases i <;> simp [embed,applyTo]
  exact DFunLike.congr_fun he A

theorem law_eval {g v : Polynomial k} {s t : k} {A B : Four k}
    (he : applyTo g s t A=applyTo g s t B*v) :
    eval ![g,v,pc s,pc t] (law A B)=0 := by
  rw [law_eq,map_sub,map_mul,eval_embed,eval_X,eval_embed,he]
  exact sub_self _

end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
section
open MvPolynomial
variable {k : Type} [Field k]
def Box (W n : ℕ) (P : Tri k) : Prop :=
  degreeOf 0 P ≤ n ∧ degreeOf 1 P ≤ n ∧ degreeOf 2 P ≤ W*n

end
section
set_option Elab.async false
set_option linter.all false
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
section
open scoped Classical
section
variable {k ι : Type} [Field k] {α : Type*}
    {Γ : Finset ι} {S T : ι → k} {g : ι → Polynomial k} {J B : Four k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
def sectionAt (ξ : k) : Four k →+* Tri k :=
  eval₂Hom C ![C ξ,«X» 2,«X» 0,«X» 1]

theorem section_eval (ξ s t : k) (p : Polynomial k) (J : Four k) :
    eval ![s,t,p.eval ξ] (sectionAt ξ J) = (applyTo p s t J).eval ξ := by
  suffices (eval ![s,t,p.eval ξ]).comp (sectionAt ξ) =
      (Polynomial.evalRingHom ξ).comp (applyTo p s t) from DFunLike.congr_fun this J
  apply ringHom_ext
  · intro r
    simp [sectionAt,applyTo]
  intro i
  fin_cases i <;> simp [sectionAt,applyTo]

theorem section_degree (ξ : k) (J : Four k) (i : Fin 3) :
    degreeOf i (sectionAt ξ J) ≤ degreeOf (![2,3,1] i) J := by
  let j : Fin 4 := ![2,3,1] i
  have hx (l : Fin 4) :
      degreeOf i (![C ξ,«X» 2,«X» 0,«X» 1] l : Tri k) ≤ if j=l then 1 else 0 := by
    fin_cases l <;> fin_cases i <;> simp [j,degreeOf_X]
  conv_lhs => rw [J.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [sectionAt,eval₂Hom_monomial,Finsupp.prod_pow]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  apply le_trans (b := ∑ l, m l * (if j=l then 1 else 0))
  · exact Finset.sum_le_sum fun l _ =>
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hx l))
  simpa [j] using monomial_le_degreeOf j hm

theorem section_box (ξ : k) {W q : ℕ}
    (hy : degreeOf 1 J ≤ W*q) (hs : degreeOf 2 J ≤ q) (ht : degreeOf 3 J ≤ q) :
    Box W q (sectionAt ξ J) :=
  ⟨(section_degree ξ J 0).trans hs,(section_degree ξ J 1).trans ht,
    (section_degree ξ J 2).trans hy⟩

private theorem section_witness [Infinite k] (hJ : J≠0) :
    ∃ p : Polynomial k, p≠0 ∧ ∀ ξ, p.eval ξ ≠ 0 → sectionAt ξ J ≠ 0 := by
  have he : ∃ x : Fin 4 → k, eval x J ≠ 0 := by
    by_contra! h
    exact hJ (MvPolynomial.funext fun x => by rw [h,map_zero])
  obtain ⟨x,hx⟩ := he
  let p := Polynomial.C (x 1)
  refine ⟨applyTo p (x 2) (x 3) J,?_,?_⟩
  · intro hz
    have eq : (Polynomial.evalRingHom (x 0)).comp (applyTo p (x 2) (x 3)) = eval x := by
      apply ringHom_ext
      · intro a; simp [applyTo,p]
      intro i; fin_cases i <;> simp [applyTo,p]
    apply hx
    rw [←eq,RingHom.comp_apply,hz,map_zero]
  intro ξ h hz
  apply h
  rw [←section_eval,hz,map_zero]

theorem good_point [Infinite k] (I : Finset α) (site : α → k)
    (hB : ∀ z∈Γ, applyTo (g z) (S z) (T z) B ≠ 0) (hJ : J≠0) :
    ∃ ξ : k, (∀ i∈I, site i≠ξ) ∧
      (∀ z∈Γ, (applyTo (g z) (S z) (T z) B).eval ξ ≠ 0) ∧ sectionAt ξ J ≠ 0 := by
  obtain ⟨p,hp,hp'⟩ := section_witness hJ
  let f := fun z => applyTo (g z) (S z) (T z) B
  let q := p * ∏ z∈Γ, f z
  have hq : q≠0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr hB)
  obtain ⟨ξ,hξ⟩ := ((I.image site) ∪ q.roots.toFinset).exists_notMem
  have hn : q.eval ξ≠0 := fun e => hξ (mem_union_right _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hq).mpr e)))
  rw [show q = p * ∏ z∈Γ, f z from rfl,Polynomial.eval_mul,Polynomial.eval_prod] at hn
  exact ⟨ξ,fun i hi h => hξ (mem_union_left _ (mem_image.mpr ⟨i,hi,h⟩)),
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn),hp' ξ (left_ne_zero_of_mul hn)⟩

end
section
variable {k ι : Type} [Field k] {Γ : Finset ι} {g : ι → Polynomial k}
    {S T : ι → k} {J : Four k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
private def unsection : Tri k →+* Four k :=
  eval₂Hom C ![«X» 2,«X» 3,«X» 1]

private theorem section_dvd (ξ : k) (P : Four k) :
    «X» 0 - C ξ ∣ P - unsection (sectionAt ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [unsection,sectionAt]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    have hx : «X» 0 - C ξ ∣ («X» j : Four k) - unsection (sectionAt ξ («X» j)) := by
      fin_cases j <;> simp [unsection,sectionAt]
    rw [map_mul,map_mul]
    rw [show p * «X» j - unsection (sectionAt ξ p) * unsection (sectionAt ξ («X» j)) =
      (p - unsection (sectionAt ξ p)) * «X» j +
      unsection (sectionAt ξ p) * («X» j - unsection (sectionAt ξ («X» j))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

theorem trim_section (ξ : k) (hJ : J ≠ 0)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    ∃ P : Four k, sectionAt ξ P ≠ 0 ∧ (∀ i, degreeOf i P ≤ degreeOf i J) ∧
      ∀ z∈Γ,applyTo (g z) (S z) (T z) P = 0 := by
  induction hd : degreeOf 0 J using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    by_cases h : sectionAt ξ J ≠ 0
    · exact ⟨J,h,fun _ => le_rfl,hz⟩
    have hdiv := section_dvd ξ J
    rw [not_ne_iff.mp h,map_zero,sub_zero] at hdiv
    obtain ⟨R,hr⟩ := hdiv
    have hp : («X» 0 - C ξ : Four k) * R ≠ 0 := hr ▸ hJ
    have hr0 := right_ne_zero_of_mul hp
    have hs (i : Fin 4) : degreeOf i J = degreeOf i («X» 0 - C ξ : Four k) + degreeOf i R := by
      rw [hr,degreeOf_mul_eq (left_ne_zero_of_mul hp) hr0]
    have hl : 1 ≤ degreeOf 0 («X» 0 - C ξ : Four k) := by
      have he := degreeOf_add_le 0 («X» 0 - C ξ : Four k) (C ξ)
      simpa [degreeOf_X] using he
    have lt : degreeOf 0 R < n := by rw [← hd,hs]; omega
    have hrz : ∀ z∈Γ,applyTo (g z) (S z) (T z) R = 0 := by
      intro z hmem
      have he := hz z hmem
      rw [hr,map_mul] at he
      apply (mul_eq_zero.mp he).resolve_left
      simpa [applyTo] using Polynomial.X_sub_C_ne_zero ξ
    obtain ⟨P,hsP,hle,hP⟩ := ih _ lt hr0 hrz rfl
    exact ⟨P,hsP,fun i => (hle i).trans (by rw [hs i]; omega),hP⟩

end
end
section
open QuadTaylor.Singular.Fine.Arrow (drift drift_sample drift_degree)
open scoped Classical
variable {k ι : Type} [Field k] {α : Type*}
    {Γ : Finset ι} {S T : ι → k} {g : ι → Polynomial k} {A B J : Four k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
theorem shift_chart (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    {ξ : k} (hξ : ∀ i∈I,site i≠ξ) :
    Chart Γ (fun z => Polynomial.taylor ξ (g z)) I (fun i => site i-ξ) value := by
  refine ⟨hN,?_,?_,fun i h => sub_ne_zero.mpr (hξ i h),?_,?_⟩
  · intro z hz
    simpa only [Polynomial.taylor_eval_sub] using hA z hz
  · intro i hi j hj e
    exact hs hi hj (sub_left_inj.mp e)
  · intro z hz w hw e
    exact hi hz hw (Polynomial.taylor_injective _ e)
  intro z hz
  rw [Polynomial.natDegree_taylor]
  exact hd z hz

theorem shift_sample (ξ s t : k) (p : Polynomial k) (H : Four k) :
    applyTo (Polynomial.taylor ξ p) s t (drift ξ 0 H) =
      Polynomial.taylor ξ (applyTo p s t H) := by
  have h := drift_sample ξ 0 s t p H
  rw [map_zero,sub_zero] at h
  exact h

theorem shift_narrow (ξ : k) (h : narrow A) : narrow (drift ξ 0 A) :=
  ⟨(drift_degree ..).trans h.1,(drift_degree ..).trans h.2⟩

theorem shift_eq (ξ : k) (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A =
      applyTo (g z) (S z) (T z) B * (g z).derivative) :
    ∀ z∈Γ, Polynomial.X^132400 ∣
      applyTo (Polynomial.taylor ξ (g z)) (S z) (T z) (drift ξ 0 B) *
        (Polynomial.taylor ξ (g z)).derivative -
      applyTo (Polynomial.taylor ξ (g z)) (S z) (T z) (drift ξ 0 A) := by
  intro z hz
  rw [shift_sample,shift_sample,he z hz,Polynomial.taylor_mul,Polynomial.taylor_derivative,
    sub_self]
  exact dvd_zero _

theorem shift_reg {ξ : k} (hB : ∀ z∈Γ,(applyTo (g z) (S z) (T z) B).eval ξ ≠ 0) :
    ∀ z∈Γ, (applyTo (Polynomial.taylor ξ (g z)) (S z) (T z) (drift ξ 0 B)).coeff 0 ≠ 0 := by
  intro z hz
  rw [shift_sample,Polynomial.taylor_coeff_zero]
  exact hB z hz

theorem shift_section_zero (ξ : k) (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    ∀ z∈Γ,eval ![S z,T z,(Polynomial.taylor ξ (g z)).coeff 0] (sectionAt ξ J) = 0 := by
  intro z h
  rw [Polynomial.taylor_coeff_zero,section_eval,hz z h,Polynomial.eval_zero]

end
end
end Aster71.Plane.Cubic.Grid.Generic
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic.Budget
set_option Elab.async false
set_option linter.all false
section
open MvPolynomial Module Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def layer (k : Type) [Field k] (w n : ℕ) : Submodule k (Tri k) where
  carrier := {P | Box w n P}
  zero_mem' := by simp [Box]
  add_mem' := by
    rintro P Q ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨(degreeOf_add_le ..).trans (max_le a d),
      (degreeOf_add_le ..).trans (max_le b e),(degreeOf_add_le ..).trans (max_le c f)⟩
  smul_mem' := by
    rintro r P ⟨a,b,c⟩
    rw [smul_eq_C_mul]
    exact ⟨(degreeOf_C_mul_le ..).trans a,
      (degreeOf_C_mul_le ..).trans b,(degreeOf_C_mul_le ..).trans c⟩

private abbrev Slots (w n:ℕ) := Fin (n+1) × Fin (n+1) × Fin (w*n+1)
private def basis (k:Type) [Field k] (w n:ℕ) (u : Slots w n) : Tri k :=
  «X» 0 ^ u.1.val * «X» 1 ^ u.2.1.val * «X» 2 ^ u.2.2.val

private theorem upper (w n : ℕ) :
    layer k w n ≤ Submodule.span k (Set.range (basis k w n)) := by
  intro P hP
  obtain ⟨a,b,c⟩ := show Box w n P from hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  let u : Slots w n :=
    (⟨i 0,Nat.lt_succ_of_le ((monomial_le_degreeOf _ hi).trans a)⟩,
    ⟨i 1,Nat.lt_succ_of_le ((monomial_le_degreeOf _ hi).trans b)⟩,
    ⟨i 2,Nat.lt_succ_of_le ((monomial_le_degreeOf _ hi).trans c)⟩)
  have hm : basis k w n u ∈ Submodule.span k (Set.range (basis k w n)) :=
    Submodule.subset_span ⟨u,rfl⟩
  convert Submodule.smul_mem _ (P.coeff i) hm using 1
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),
    Fin.prod_univ_three,smul_eq_C_mul]
  simp only [basis,u,mul_assoc]

def filt (k : Type) [Field k] {w : ℕ} (hw : 1≤w) : Filtered k (Tri k) where
  W := layer k w
  finite n := by
    letI := Module.Finite.span_of_finite k (Set.finite_range (basis k w n))
    exact Module.Finite.of_injective (Submodule.inclusion (upper w n)) (Submodule.inclusion_injective _)
  mono := by
    rintro n m h P ⟨a,b,c⟩
    exact ⟨a.trans h,b.trans h,c.trans (Nat.mul_le_mul_left w h)⟩
  one := by change Box w 0 (1:Tri k); simp [Box]
  mul := by
    rintro n m P Q ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add a d),
      (degreeOf_mul_le ..).trans (Nat.add_le_add b e),
      (degreeOf_mul_le ..).trans ((Nat.add_le_add c f).trans (Nat.mul_add ..).ge)⟩
  all P := by
    refine ⟨degreeOf 0 P+degreeOf 1 P+degreeOf 2 P,1,isUnit_one,?_⟩
    rw [one_mul]
    exact ⟨by omega,by omega,le_trans (by omega : degreeOf 2 P≤degreeOf 0 P+degreeOf 1 P+degreeOf 2 P) (Nat.le_mul_of_pos_left _ hw)⟩

theorem growth (k : Type) [Field k] {w : ℕ} (hw : 1≤w) : Growth (filt k hw) (6*w) := by
  refine ⟨1,fun n => ?_⟩
  letI := Module.Finite.span_of_finite k (Set.finite_range (basis k w n))
  have h : finrank k (layer k w n) ≤ (n+1)*((n+1)*(w*n+1)) := by
    refine (Submodule.finrank_mono (upper w n)).trans ?_
    simpa [Set.finrank,Slots] using finrank_range_le_card (R:=k) (basis k w n)
  calc
    _ ≤ 6*((n+1)*((n+1)*(w*(n+1)))) := Nat.mul_le_mul_left 6
      (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [mul_add,mul_one];omega))))
    _ = _ := by ring

theorem free {w : ℕ} (hw : 1≤w) {ι : Type} {Γ : Finset ι} {φ : ι → Tri k →ₐ[k] k} :
    Free (filt k hw) Γ φ := by
  apply Free.standard
  intro i
  change Box w 2 («X» i : Tri k)
  fin_cases i <;> simp [Box,degreeOf_X] <;> omega
end
section
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  {α ι : Type*} {Γ : Finset α}
  {W : Filtered k R} {Λ : Finset α} {I : Finset ι} {φ : α → R →ₐ[k] k} {hit : ι → α → Prop}
  {C : ℕ}
set_option maxHeartbeats 1850000
set_option maxRecDepth 12000
def fast (W : Filtered k R) : Filtered k R where
  W n := W.W (2*n)
  finite n := W.finite _
  mono := fun _ _ h => W.mono (Nat.mul_le_mul_left _ h)
  one := W.one
  mul := by
    intro n m f g hf hg
    rw [Nat.mul_add]
    exact W.mul hf hg
  all := by
    intro f
    obtain ⟨n,u,hu,h⟩ := W.all f
    exact ⟨n,u,hu,W.mono (show n≤2*n by omega) h⟩

private theorem low {P Q : Ideal R} {f : R} (hp : P.IsPrime) (hh : P.height ≤ 1)
    (hQ : Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes) : Q.height ≤ 2 := by
  have hpri : P.IsPrincipal := by
    by_cases he : P = ⊥
    · subst P; infer_instance
    have h₀ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr he)
    rw [Ideal.height_bot,zero_add] at h₀
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hh h₀)
  obtain ⟨a,ha⟩ := hpri
  have he : P ⊔ Ideal.span ({f} : Set R) = Ideal.span ({a,f} : Set R) := by
    rw [ha,←Ideal.span_union]
    simp [Set.pair_comm]
  rw [he] at hQ
  have hf : ({a,f} : Set R).Finite := (Set.finite_singleton f).insert a
  have hc : ({a,f} : Set R).ncard ≤ 2 := by simpa using Set.ncard_insert_le a {f}
  exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span hf hQ).trans (by exact_mod_cast hc)

private theorem rise {P : Ideal R} {d : ℕ}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (ht : Tests (fast W) Λ I φ hit) (hf : Free W Λ φ)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime) (hh : P.height ≤ 2)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ z))
    (next : ∀ f : R, ∀ Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes, ∀ A ⊆ Γ,
      (∀ z∈A, Q ≤ RingHom.ker (φ z)) → Lower W Q A d C) :
    Lower W P Γ (d+1) ((d+1)*((2*194310)*C)) := by
  by_cases h₁ : 1 < Γ.card
  · obtain ⟨b,f,T,hb,hf₁,hf₂,hT,hf₃,hcount⟩ := ht.cut hs ha hN hA hd h₁
    have hc : Γ.card*(2*b) ≤ 2*194310*T.card := by
      rw [mul_left_comm, mul_assoc]
      exact Nat.mul_le_mul_left 2 hcount
    exact Lower.up hp (fun z hz => ha z (hT hz)) (b:=2*b) hf₁ hf₂ hf₃
      (by omega) hc (fun Q hQ A hAT => next f Q hQ A (hAT.trans hT))
  by_cases h₀ : Γ=∅
  · exact Lower.empty h₀
  obtain ⟨z,hz⟩ := card_eq_one.mp (show Γ.card=1 by
    have hx := card_pos.mpr (nonempty_iff_ne_empty.mpr h₀)
    omega)
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := hf P hp hh z (hs (by simp [hz]))
  have ha' (w : α) (hw : w∈Γ) : φ w f=0 := by
    have : w=z := by simpa [hz] using hw
    exact this.symm ▸ hf₂
  exact Lower.up hp ha hf₁ hf₃ ha' Dp (by omega) (next f)

private theorem middle {P : Ideal R}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ ↑Λ) (ht : Tests (fast W) Λ I φ hit) (hf : Free W Λ φ)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime) (hh : P.height ≤ 1)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ z)) :
    Lower W P Γ 2 (2*(2*194310)^2) := by
  refine rise (d:=1) (C:=1*((2*194310)*1)) hN hA hd ht hf hs hp (hh.trans Dp) ha ?_
  intro f Q hQ B hB hb
  refine rise (d:=0) (C:=1) hN hA hd ht hf (hB.trans hs) hQ.1.1 (low hp hh hQ) hb ?_
  intro F J hJ A hA₀ hh'
  exact Lower.points hh' (hi.mono (fun _ hz => hs (hB (hA₀ hz))))

private theorem finish {r : ℕ} (hg : Growth W C)
    (h : Lower W ⊥ Λ 3 (6*r)) : Λ.card ≤ C*r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨M,hM⟩ := hg
  apply cube_limit (c:=c+M)
  intro n
  calc
    Λ.card*n^3 ≤ 6*r*W.width ⊥ (n+c) := hc n
    _ = r*(6*W.width ⊥ (n+c)) := by ring
    _ ≤ r*(6*finrank k (W.W (n+c))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (W.width_le ..))
    _ ≤ r*(C*(n+c+M)^3) := Nat.mul_le_mul_left _ (hM _)
    _ = C*r*(n+(c+M))^3 := by ring

variable (W Λ I φ hit)

theorem project_cut
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ ↑Λ) (ht : Tests (fast W) Λ I φ hit) (hf : Free W Λ φ) (hg : Growth W C)
    (F : R) (hF : F ≠ 0) {a : ℕ} (hmem : F∈W.W a) (ha : 0<a)
    (hz : ∀ z∈Λ, φ z F=0) :
    Λ.card ≤ C*a*(2*194310)^2 := by
  rw [mul_assoc C]
  apply finish hg
  rw [show 6*(a*(2*194310)^2)=3*(a*(2*(2*194310)^2)) by ring]
  refine Lower.up (d:=2) (P:=⊥) (r:=a) (by infer_instance) (fun _ _ => bot_le)
    hmem (by simpa using hF) hz ha (Nat.mul_comm _ _).le ?_
  intro Q hQ A hA' hq
  rw [bot_sup_eq] at hQ
  exact middle hN hA hd hi ht hf hA' hQ.1.1
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ) hq

end
end Aster71.Plane.Cubic.Grid.Generic.Budget
end
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical Pointwise
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
section
variable {σ R : Type} [CommRing R] [IsDomain R] {wt : σ → ℕ} {P Q : MvPolynomial σ R}
private abbrev crest (wt : σ → ℕ) (P : MvPolynomial σ R) :=
  weightedHomogeneousComponent wt (weightedTotalDegree wt P) P
private theorem crest_ne (wt : σ → ℕ) (h : P≠0) : crest wt P ≠ 0 := by
  obtain ⟨e,he,hg⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr h) (Finsupp.weight wt)
  have hh : Finsupp.weight wt e=weightedTotalDegree wt P := hg.symm
  have hx : e ∈ (crest wt P).support := by
    rwa [mem_support_iff,crest,coeff_weightedHomogeneousComponent,ite_eq_left hh,←mem_support_iff]
  exact support_nonempty.mp ⟨e,hx⟩
private theorem crest_coeff {e : σ →₀ ℕ}
    (h : Finsupp.weight wt e = weightedTotalDegree wt P + weightedTotalDegree wt Q) :
    (P*Q).coeff e=(crest wt P*crest wt Q).coeff e := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hxy
  simp only [crest,coeff_weightedHomogeneousComponent]
  replace hxy : x+y=e := mem_antidiagonal.mp hxy
  rw [← hxy,map_add] at h
  by_cases hp : P.coeff x=0
  · simp [hp]
  by_cases hq : Q.coeff y=0
  · simp [hq]
  have h₁ := le_weightedTotalDegree wt (mem_support_iff.mpr hp)
  have h₂ := le_weightedTotalDegree wt (mem_support_iff.mpr hq)
  rw [ite_eq_left (by omega : Finsupp.weight wt x=weightedTotalDegree wt P),
      ite_eq_left (by omega : Finsupp.weight wt y=weightedTotalDegree wt Q)]
theorem weight_mul (wt : σ → ℕ) (hp : P≠0) (hq : Q≠0) :
    weightedTotalDegree wt (P*Q)=weightedTotalDegree wt P+weightedTotalDegree wt Q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
    rw [map_add]
    exact Nat.add_le_add (le_weightedTotalDegree _ hx) (le_weightedTotalDegree _ hy)
  obtain ⟨e,he⟩ := support_nonempty.mpr (mul_ne_zero (crest_ne wt hp) (crest_ne wt hq))
  have h₁ : IsWeightedHomogeneous wt (crest wt P) (weightedTotalDegree wt P) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have h₂ : IsWeightedHomogeneous wt (crest wt Q) (weightedTotalDegree wt Q) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hh := h₁.mul h₂ (mem_support_iff.mp he)
  have hd : e ∈ (P*Q).support := by rwa [mem_support_iff,crest_coeff hh,←mem_support_iff]
  exact hh ▸ le_weightedTotalDegree wt hd
end
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {F G : Poly k}

def altitude (N : ℕ) (f : Poly k) :=
  f.support.sup (fun u => (f.coeff u).natDegree+N*(u 0+u 1))

private def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

private theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

private theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

private theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

private def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

private theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

private theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp


private def weight (N : ℕ) (i : Option Coord) := i.elim 1 ![N,N,0,0]

private theorem weight_eq (N n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight N) (a.optionElim n) = n + N*(a 0+a 1) := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option]
  simp [weight,Fin.sum_univ_succ,smul_eq_mul]
  ring

private theorem altitude_eq (N : ℕ) (F : Poly k) :
    altitude N F = weightedTotalDegree (weight N) (wide F) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [←weight_eq]
    exact le_weightedTotalDegree _ hi
  apply Finset.sup_le
  intro a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans
    (Finset.le_sup (f:=fun u => (F.coeff u).natDegree+N*(u 0+u 1)) (mem_support_iff.mpr hn))

theorem altitude_mul {f g : Poly k} (hf : f≠0) (hg : g≠0) (N : ℕ) :
    altitude N (f*g)=altitude N f+altitude N g := by
  rw [altitude_eq,altitude_eq,altitude_eq,map_mul,weight_mul _ (wide_ne hf) (wide_ne hg)]

end
section
open MvPolynomial Finset
open scoped Classical
section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
private theorem minimal_pick {R ι I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    (Γ : Finset ι) (e : ι → (I → R) →ₗ[R] R)
    (M : (J → R) →ₗ[R] (I → R)) (hm : Function.Injective M)
    (hk : ∀ z∈Γ,∀ f,e z (M f)=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card J ≤ Fintype.card I ∧
    ∀ f : I → R, (∀ z∈Δ,e z f=0) → ∀ z∈Γ,e z f=0 := by
  let ok (s : Finset ι) := ∀ f : I → R, (∀ z∈s,e z f=0) → ∀ z∈Γ,e z f=0
  let W := Γ.powerset.filter ok
  have hw : Γ∈W := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ h => h⟩
  obtain ⟨Δ,hΔ,hmin⟩ := exists_min_image W Finset.card ⟨_,hw⟩
  obtain ⟨hd,ha⟩ := mem_filter.mp hΔ
  have hs := mem_powerset.mp hd
  refine ⟨Δ,hs,?_,ha⟩
  have sep (i : Δ) : ∃ x : I → R, e i x ≠ 0 ∧ ∀ j : Δ, j≠i → e j x = 0 := by
    have he : ¬ok (Δ.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok at he
    push Not at he
    obtain ⟨x,hx,z,hz,hn⟩ := he
    refine ⟨x,?_,fun j hj => hx j (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)⟩
    intro hi
    refine hn (ha x ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (mem_erase.mpr ⟨h,hb⟩)
  choose x hx he using sep
  let B := Pi.basisFun R J
  let v : (↥Δ ⊕ J) → I → R := Sum.elim x (fun j => M (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : Δ, d (.inl i) • x i) + (∑ j : J, d (.inr j) • M (B j)) = 0 at h
    have hl (i : Δ) : d (.inl i) = 0 := by
      have ho := congrArg (e i) h
      simp only [map_add,map_zero,map_sum,map_smul,hk _ (hs i.property),smul_zero,
        sum_const_zero,add_zero] at ho
      rw [Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * e i (x i) = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,← map_smul,← map_sum] at h
    have hz : (∑ j : J,d (.inr j) • B j) = 0 := hm (h.trans (map_zero M).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  simpa only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] using hli.fintype_card_le_finrank

theorem rows_pick_core {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ)
    (hpack : ∃ H : (Col (D-δ) (B-1) (L-1)→Polynomial k) →ₗ[Polynomial k]
        (Col D B L→Polynomial k), Function.Injective H ∧ ∀ f, pack (H f) = F * pack f)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-1) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 := by
  obtain ⟨M,hm,hp⟩ := hpack
  let v (z : ι) := ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)]
  let e (z : ι) : (Col D B L → Polynomial k) →ₗ[Polynomial k] Polynomial k :=
    { toFun := fun f => eval (v z) (pack f)
      map_add' := by
        intro f h
        simp only [pack,Pi.add_apply,map_add,add_mul,sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [pack,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum,eval_C,
          RingHom.id_apply] }
  refine minimal_pick Γ e M hm ?_
  intro z hz f
  change eval (v z) (pack (M f))=0
  rw [hp,map_mul,show eval (v z) F=0 from hv z hz,zero_mul]
end
section
variable {k ι : Type} [Field k] [Fintype ι]
local notation "M" => MvPolynomial (Fin 4) (Polynomial k)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 450000
def idx (i j a b : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 a + Finsupp.single 3 b

theorem idx_eq {i j a b i' j' a' b' : ℕ} (h : idx i j a b = idx i' j' a' b') :
    i=i' ∧ j=j' ∧ a=a' ∧ b=b' := by
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  have h₂ := DFunLike.congr_fun h 2
  have h₃ := DFunLike.congr_fun h 3
  simp [idx,Finsupp.single_apply] at h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem idx_mon {R : Type} [CommRing R] (i j a b : ℕ) :
    («X» 0 ^ i * «X» 1 ^ j * «X» 2 ^ a * «X» 3 ^ b : MvPolynomial (Fin 4) R) =
    monomial (idx i j a b) 1 := by
  simp only [idx,X_pow_eq_monomial,monomial_mul_monomial,one_mul]

theorem idx_coeff {R : Type} [CommRing R] (m : ι → Fin 4 →₀ ℕ) (hi : Function.Injective m)
    (f : ι → R) (e : ι) :
    (∑ a, C (f a) * monomial (m a) (1:R)).coeff (m e) = f e := by
  rw [coeff_sum,Finset.sum_eq_single e]
  · simp [coeff_C_mul,coeff_monomial]
  · intro a _ h
    simp [coeff_C_mul,coeff_monomial,hi.ne h,hi.ne (Ne.symm h)]
  simp

theorem lift_dvd (α : k) (m : ι → Fin 4 →₀ ℕ) (hi : Function.Injective m)
    (P : ι → M) (hp : ∀ a, MvPolynomial.map (Polynomial.evalRingHom α) (P a) =
      monomial (m a) 1) (n : ℕ) (f : ι → Polynomial k) :
    C (px - pc α)^n ∣ (∑ a, C (f a) * P a) ↔ ∀ a, (px - pc α)^n ∣ f a := by
  let t : Polynomial k := px - pc α
  have ht : t ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hc : (C t : M) ≠ 0 := by simpa using ht
  constructor
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ'] at h
      have hz : (C t : M) ∣ ∑ a, C (f a) * P a := (dvd_mul_right ..).trans h
      have e := map_dvd (MvPolynomial.map (Polynomial.evalRingHom α)) hz
      simp only [t,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_sub,Polynomial.eval_X,
        Polynomial.eval_C,sub_self,map_zero,zero_dvd_iff,map_sum,map_mul,hp] at e
      have hs (a : ι) : t ∣ f a := by
        apply Polynomial.dvd_iff_isRoot.mpr
        rw [Polynomial.IsRoot.def,←idx_coeff m hi (fun b => (f b).eval α) a,e] <;> simp
      choose g hg using hs
      have he : (∑ a, C (f a) * P a) = C t * ∑ a, C (g a) * P a := by
        simp only [hg,map_mul,mul_assoc,Finset.mul_sum]
      rw [he] at h
      have h' := ih g ((mul_dvd_mul_iff_left hc).mp h)
      intro a
      rw [hg,pow_succ']
      exact mul_dvd_mul_left t (h' a)
  intro h
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (by simpa using map_dvd C (h a)) _

end
section
variable {k : Type} [Field k] {D B L : ℕ}
set_option maxHeartbeats 1000000
def indexOf (u : Fin 4 →₀ ℕ) : Index := ((u 0,u 1),u 2,u 3)
def key (e : Col D B L) := idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2

theorem indexOf_key (e : Col D B L) : indexOf (key e) = e.val := by
  simp [key,idx,indexOf,Finsupp.single_apply]

theorem key_indexOf (u : Fin 4 →₀ ℕ) (hu : indexOf u ∈ box D B L) :
    key (⟨indexOf u,hu⟩ : Col D B L) = u := by
  ext i
  fin_cases i <;> simp [key,idx,indexOf,Finsupp.single_apply]

theorem pack_coeff (f : Col D B L→Polynomial k) (e : Col D B L) :
    (pack f).coeff (key e) = f e := by
  simp only [pack,mon,idx_mon]
  apply idx_coeff (key (D:=D) (B:=B) (L:=L))
  intro a b h
  apply Subtype.ext
  simpa only [indexOf_key] using congrArg indexOf h

theorem pack_inj : Function.Injective (pack (k:=k) (D:=D) (B:=B) (L:=L)) := by
  intro f g h
  funext e
  rw [← pack_coeff f e,← pack_coeff g e,h]

theorem pack_add (f g : Col D B L→Polynomial k) : pack (f+g) = pack f + pack g := by
  simp [pack,add_mul,Finset.sum_add_distrib]

theorem pack_smul (a : Polynomial k) (f : Col D B L→Polynomial k) :
    pack (a • f) = C a * pack f := by
  simp [pack,mul_assoc,Finset.mul_sum]

theorem pack_support (f : Col D B L→Polynomial k) :
    ∀ u∈(pack f).support, u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L := by
  intro u hu
  change (indexOf u).1.1 + (indexOf u).1.2 ≤ D ∧ (indexOf u).1.2 ≤ B ∧
    (indexOf u).2.1 ≤ L ∧ (indexOf u).2.2 ≤ L
  rw [← mem_box]
  by_contra h
  apply mem_support_iff.mp hu
  rw [pack,coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have he : key e ≠ u := by
    rintro rfl
    apply h
    rw [indexOf_key]
    exact e.property
  unfold key at he
  simp only [mon,idx_mon,coeff_C_mul,coeff_monomial,if_neg he,mul_zero]

theorem unpack_eq (G : Poly k)
    (hw : ∀ u∈G.support, u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    pack (fun e : Col D B L => G.coeff (key e)) = G := by
  apply MvPolynomial.ext
  intro u
  by_cases hu : indexOf u ∈ box D B L
  · simpa only [key_indexOf] using pack_coeff (fun e : Col D B L => G.coeff (key e))
      (⟨indexOf u,hu⟩ : Col D B L)
  · have h (P : Poly k) (hp : ∀ w∈P.support, w 0+w 1≤D ∧ w 1≤B ∧ w 2≤L ∧ w 3≤L) :
        P.coeff u = 0 := by
      by_contra hn
      exact hu (mem_box.mpr (hp u (mem_support_iff.mpr hn)))
    exact (h _ (pack_support _)).trans (h _ hw).symm

open scoped Pointwise in
theorem mul_pack (F:Poly k) (δ D B L:ℕ)
    (hd:δ≤D) (hb:1≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1≤δ ∧ u 1≤1 ∧ u 2≤1 ∧ u 3≤1) :
    ∃ H : (Col (D-δ) (B-1) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k),
         Function.Injective H ∧ ∀ f, pack (H f) = F * pack f := by
  let H (f : Col (D-δ) (B-1) (L-1)→Polynomial k) (e : Col D B L) :=
    (F * pack f).coeff (key e)
  have E (f : Col (D-δ) (B-1) (L-1)→Polynomial k) : pack (H f) = F * pack f := by
    apply unpack_eq
    intro u hu
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := hw a ha
    have h₂ := pack_support f b hb'
    simp only [Finsupp.add_apply]
    omega
  let A : (Col (D-δ) (B-1) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k) :=
    { toFun := H
      map_add' := by
        intro f g
        apply pack_inj
        rw [pack_add,E,E,E,pack_add,mul_add]
      map_smul' := by
        intro a f
        change H (a • f) = a • H f
        apply pack_inj
        rw [pack_smul,E,E,pack_smul,mul_left_comm] }
  refine ⟨A,?_,E⟩
  intro f g h
  apply pack_inj
  apply mul_left_cancel₀ hf
  change H f = H g at h
  rw [← E,← E,h]

end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
theorem rows_pick {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ) (hd:δ≤D) (hb:1≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1≤δ ∧ u 1≤1 ∧ u 2≤1 ∧ u 3≤1)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-1) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 :=
  rows_pick_core Γ g S T F δ D B L (mul_pack F δ D B L hd hb hl hf hw) hv
end
section
variable {k : Type} [Field k] {D B L N R : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 500000
def read (g : Polynomial k) (s t : k) (f : Col D B L → Polynomial k) :=
  eval ![g,g.derivative,pc s,pc t] (pack f)

theorem read_degree (s t : k) (g : Polynomial k) (f : Col D B L → Polynomial k)
    (hg : g.natDegree ≤ N)
    (hf : ∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) :
    (read g s t f).natDegree ≤ R := by
  rw [read,pack,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
  simp only [mon,map_mul,map_pow,eval_X,eval_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  refine (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left ?_ _).trans (hf e))
  refine (Polynomial.natDegree_mul_le ..).trans
    ((Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl).trans
    ((Nat.add_le_add (Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl) le_rfl).trans ?_))
  have hg' := (Polynomial.natDegree_derivative_le g).trans ((Nat.sub_le _ _).trans hg)
  change ((g^e.val.1.1).natDegree + (g.derivative ^e.val.1.2).natDegree + (pc s^e.val.2.1).natDegree) + (pc t^e.val.2.2).natDegree ≤ N*(e.val.1.1+e.val.1.2)
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,
    Nat.mul_add,Nat.mul_comm N,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg')

theorem tube_eval {α r : k} {g : Polynomial k} (s t : k) (hg : g.eval α = r)
    {F : Poly k} {n : ℕ} (h : C (px-pc α)^n ∣ tube α r F) :
    (px-pc α)^n ∣ eval ![g,g.derivative,pc s,pc t] F := by
  subst r
  obtain ⟨q,hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p:=g) (a:=α)
  have he : pc (g.eval α) + (px-pc α)*g.derivative + (px-pc α)^2*(-q.derivative) = g := by
    have he := congrArg Polynomial.derivative hq
    simp only [Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
      Polynomial.derivative_mul,sub_zero,one_mul] at he
    rw [he]
    rw [mul_add,← hq]; ring
  let v := eval ![-q.derivative,g.derivative,pc s,pc t]
  have hc : v.comp (tube α (g.eval α)) = eval ![g,g.derivative,pc s,pc t] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [v,tube]
    intro i
    fin_cases i <;> simp [v,tube]
    simpa only [mul_neg] using he
  rw [←hc,RingHom.comp_apply]
  simpa only [v,map_pow,eval_C] using map_dvd v h

theorem read_add (s t : k) (g : Polynomial k) (f f' : Col D B L → Polynomial k) :
    read g s t (f + f') = read g s t f + read g s t f' := by
  simp [read,pack,add_mul,Finset.sum_add_distrib]

theorem read_smul (s t : k) (g : Polynomial k) (c : k) (f : Col D B L → Polynomial k) :
    read g s t (c • f) = c • read g s t f := by
  simp only [read,pack,map_sum,map_mul,Pi.smul_apply,eval_C,
    Polynomial.smul_eq_C_mul,mul_assoc,Finset.mul_sum]

end
end
end Aster71.Plane.Cramer
end
set_option maxHeartbeats 550000
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private theorem lower_degree (J : Finset κ) (site : κ → k)
    (hs : Set.InjOn site ↑J) (n : ℕ) {P : Polynomial k} (hP : P ≠ 0)
    (h : ∀ i ∈ J, (px-pc (site i))^n ∣ P) : n*J.card ≤ P.natDegree := by
  have hv : (∏ i ∈ J, (px-pc (site i))^n) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow,Nat.mul_comm] using hh

/-- Retain only the coefficients from degree m up. Any nonzero polynomial
in a coordinate of the given subspace has a nonzero leading coefficient there. -/
private theorem band {Δ : Finset ι} (U : Submodule k (↥Δ → Polynomial k))
    (R m : ℕ) (h : ∀ f ∈ U, ∀ z, f z ≠ 0 → m ≤ (f z).natDegree ∧ (f z).natDegree ≤ R) :
    finrank k U ≤ Δ.card*(R+1-m) := by
  let T : U →ₗ[k] ((↥Δ × Fin (R+1-m)) → k) :=
    { toFun := fun f i => (f.val i.1).coeff (m + i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    funext z
    change f.val z = 0
    by_contra hn
    obtain ⟨hl,hu⟩ := h f.val f.property z hn
    let i : Fin (R+1-m) := ⟨(f.val z).natDegree-m,by omega⟩
    have he := congrFun hf (z,i)
    change (f.val z).coeff (m+((f.val z).natDegree-m)) = 0 at he
    rw [Nat.add_sub_of_le hl] at he
    exact Polynomial.leadingCoeff_ne_zero.mpr hn he
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem image_le (Δ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L N A n R : ℕ) (hs : Set.InjOn site ↑I)
    (hdeg : ∀ z∈Δ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Δ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (ha : n*A ≤ R) (U : Submodule k (Col D B L→Polynomial k)) [Module.Finite k U]
    (hu : ∀ f∈U, (∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) ∧
      ∀ i∈I, C (px-pc (site i)) ^ n ∣ tube (site i) (value i) (pack f)) :
    ∃ E : U →ₗ[k] (↥Δ→Polynomial k),
      (∀ f z, E f z = eval ![g z.val,(g z.val).derivative,pc (S z.val),pc (T z.val)] (pack f.val)) ∧
      finrank k (LinearMap.range E) ≤ Δ.card * (R+1-n*A) := by
  let E : U →ₗ[k] (↥Δ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by
        intro f g
        funext z
        exact read_add _ _ _ _ _
      map_smul' := by
        intro c f
        funext z
        exact read_smul _ _ _ c _ }
  refine ⟨E,fun f z => rfl,band _ _ _ ?_⟩
  rintro _ ⟨f,rfl⟩ z hn
  obtain ⟨hf,hc⟩ := hu f.val f.property
  refine ⟨?_,read_degree _ _ _ _ (hdeg z.val z.property) hf⟩
  refine (Nat.mul_le_mul_left n (hit z.val z.property)).trans
    (lower_degree _ site (hs.mono (filter_subset _ _)) n hn ?_)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact tube_eval (S z.val) (T z.val) he (hc i hi)

end Aster71.Plane.Cramer
end
