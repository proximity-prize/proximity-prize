import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import Mathlib.RingTheory.Multiplicity
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace Aster71.Plane.QuadTaylor.FormalFlow
variable {A K : Type} [CommRing A] [IsDomain A] [CommRing K] [IsDomain K]
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
/-- The exact prime exponent of a square is even, including when the
coefficient is taken modulo a prime that has not been normalized. -/
theorem pole_square_factor {π a c : A} {n : ℕ} (hπ : Prime π) (hc : ¬ π ∣ c)
    (h : a^2 = π^n*c) : ∃ m b, n=2*m ∧ a=π^m*b ∧ b^2=c := by
  have take {u : A} (h : π ∣ u^2) : π ∣ u := by
    rw [pow_two] at h
    exact (hπ.dvd_mul.mp h).elim id id
  induction n using Nat.twoStepInduction generalizing a with
  | zero =>
    exact ⟨0,a,rfl,by simp,by simpa using h⟩
  | one =>
    obtain ⟨b,hb⟩ := take (h.symm ▸ (show π ∣ π^1*c by rw [pow_one]; exact dvd_mul_right _ _))
    have hh : π * (π*b^2) = π*c := by
      rw [pow_one,hb] at h
      calc
        π * (π*b^2) = (π*b)^2 := by ring
        _ = π*c := h
    exact (hc ⟨b^2,(mul_left_cancel₀ hπ.ne_zero hh).symm⟩).elim
  | more n ih _ =>
    have hp : π ∣ π^(n+2)*c := by
      refine ⟨π^(n+1)*c,?_⟩
      rw [pow_succ',mul_assoc]
    obtain ⟨b,hb⟩ := take (h.symm ▸ hp)
    have hh : π^2 * b^2 = π^2 * (π^n*c) := by
      rw [hb,pow_add,mul_pow] at h
      linear_combination h
    obtain ⟨m,d,hm,hd,hc'⟩ := ih (mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) hh)
    exact ⟨m+1,d,by omega,by rw [hb,hd,pow_succ']; ring,hc'⟩

/-- Leading reduction for the general quadratic law at a denominator prime.
The coefficient of `P² J` is retained, allowing both leading branches. -/
theorem pole_initial (ρ : A →+* K) {π P Q B J J₀ E U V W C₃ C₂ C₁ C₀ : A}
    {r : ℕ} (hπ : π ≠ 0) (hz : ρ π = 0) (hr : 0 < r)
    (hq : Q = π^r*B) (hj : J = π^r*J₀)
    (h : E*J^2+(U*P^2+V*P*Q+W*Q^2)*Q*J+
      (C₃*P^3+C₂*P^2*Q+C₁*P*Q^2+C₀*Q^3)*Q^3=0) :
    ρ J₀ * (ρ E * ρ J₀ + ρ U * (ρ P)^2 * ρ B) = 0 := by
  let F := E*J₀^2 + (U*P^2+V*P*Q+W*Q^2)*B*J₀ +
    (C₃*P^3+C₂*P^2*Q+C₁*P*Q^2+C₀*Q^3)*π^r*B^3
  have hf : π^(2*r)*F = π^(2*r)*0 := by
    rw [mul_zero,pow_mul,pow_two]
    unfold F
    rw [hq,hj] at h
    rw [hq]
    linear_combination h
  have reduced := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hπ) hf)
  have hpow : ρ (π^r) = 0 := by rw [map_pow,hz,zero_pow hr.ne']
  have hq₀ : ρ Q = 0 := by rw [hq,map_mul,hpow,zero_mul]
  simp only [F,map_add,map_mul,map_pow,map_zero,hq₀,hpow,hz,zero_pow hr.ne',mul_zero,zero_add,add_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)] at reduced
  linear_combination reduced

/-- Completing the square identifies the two leading polar terms of a
quadratic law whose slope-cubic term does not vanish at the prime. -/
theorem pole_balanced (ρ : A →+* K) {π P Q B J J₀ E V W C₃ C₂ C₁ C₀ : A}
    {r : ℕ} (hπ : Prime π) (hz : ρ π = 0) (hr : 0 < r)
    (hq : Q = π^r*B) (hj : J = π^r*J₀)
    (hP : ρ P ≠ 0) (hB : ρ B ≠ 0) (hE : ρ E ≠ 0) (hC : ρ C₃ ≠ 0)
    (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 0)
    (h : E*J^2+(V*P+W*Q)*Q^2*J+
      (C₃*P^3+C₂*P^2*Q+C₁*P*Q^2+C₀*Q^3)*Q^3=0) :
    ∃ n U, r=2*n ∧ ρ J₀=0 ∧
      (ρ U)^2=-(4*ρ E*ρ C₃*(ρ P)^3*(ρ B)^3) := by
  let C := C₃*P^3+C₂*P^2*Q+C₁*P*Q^2+C₀*Q^3
  let L := V*P+W*Q
  let Z := 2*E*J+L*Q^2
  let F := (L^2*Q-4*E*C)*B^3
  have hpow : ρ (π^r) = 0 := by rw [map_pow,hz,zero_pow hr.ne']
  have hq₀ : ρ Q = 0 := by rw [hq,map_mul,hpow,zero_mul]
  have hF : ρ F=-(4*ρ E*ρ C₃*(ρ P)^3*(ρ B)^3) := by
    simp only [F,C,L,map_add,map_sub,map_mul,map_pow,map_ofNat,hq₀,mul_zero,zero_add,add_zero,zero_mul,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)]
    ring
  have hFd : ¬ π ∣ F := by
    rintro ⟨a,ha⟩
    rw [ha,map_mul,hz,zero_mul] at hF
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hE) hC)
      (pow_ne_zero _ hP)) (pow_ne_zero _ hB)) hF.symm
  have hZ : Z^2 = π^(3*r)*F := by
    rw [show 3*r=r*3 by omega,pow_mul]
    unfold Z F
    have hu : (π^r)^3*B^3 = Q^3 := by rw [←mul_pow,←hq]
    calc
      (2*E*J+L*Q^2)^2 = Q^3*(L^2*Q-4*E*C) := by
        dsimp only [L,C]
        linear_combination 4*E*h
      _ = (π^r)^3 * ((L^2*Q-4*E*C)*B^3) := by rw [← hu]; ring
  obtain ⟨m,U,hm,hU,hU₂⟩ := pole_square_factor hπ hFd hZ
  let n := r/2
  have hrn : r=2*n := by omega
  have hmn : m=r+n := by omega
  have hn : n ≠ 0 := by omega
  have hh : π^r*(2*E*J₀+L*π^r*B^2) = π^r*(π^n*U) := by
    rw [←mul_assoc _ _ U,←pow_add,←hmn,←hU]
    unfold Z
    rw [hj,hq]
    ring
  have he := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) hh)
  have hpow' : ρ (π^n)=0 := by rw [map_pow,hz,zero_pow hn]
  simp only [map_add,map_mul,map_pow,map_ofNat,hpow,hpow',hz,zero_pow hr.ne',zero_pow hn,mul_zero,zero_mul,add_zero] at he
  exact ⟨n,U,hrn,(mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 hE),
    (by rw [←map_pow,hU₂,hF])⟩

end Aster71.Plane.QuadTaylor.FormalFlow
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
section
variable {k : Type} [Field k]
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
namespace PoleChart

abbrev Front (k : Type) [Field k] := MvPolynomial {i : Fin 4 // i ≠ 2} k

def expose : Form k ≃+* Polynomial (Front k) :=
  (renameEquiv k (Equiv.optionSubtypeNe (2 : Fin 4)).symm).toRingEquiv.trans
    (optionEquivLeft k {i : Fin 4 // i ≠ 2}).toRingEquiv

theorem expose_degree (F : Form k) : (expose F).natDegree = degreeOf 2 F :=
  (degreeOf_eq_natDegree 2 F).symm

theorem expose_const (F : Form k) (h : degreeOf 2 F=0) :
    expose F=Polynomial.C ((expose F).coeff 0) :=
  Polynomial.eq_C_of_natDegree_eq_zero ((expose_degree F).trans h)

private theorem expose_X_ne {i : Fin 4} (hi : i ≠ 2) :
    expose (X i : Form k) = Polynomial.C (X ⟨i,hi⟩) := by
  simp [expose,Equiv.optionSubtypeNe_symm_apply,hi]

theorem expose_pderiv (F : Form k) :
    expose (pderiv 2 F) = (expose F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [expose]
  | add P Q hP hQ => simp only [map_add,hP,hQ,Polynomial.derivative_add]
  | mul_X P i hP =>
    have hx : expose (pderiv 2 (X i : Form k)) = (expose (X i : Form k)).derivative := by
      by_cases h : i=2
      · subst i; simp [expose,Equiv.optionSubtypeNe_symm_apply]
      · rw [pderiv_X_of_ne h,map_zero,expose_X_ne h,Polynomial.derivative_C]
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hP,hx]

def coeffIdeal (T : Form k) : Ideal (Front k) :=
  Ideal.span {((expose T).coeff 0)}

def residue (T : Form k) : Form k →+* Polynomial (Front k ⧸ coeffIdeal T) :=
  (Polynomial.mapRingHom (Ideal.Quotient.mk _)).comp expose.toRingHom

theorem prime_coeffIdeal {T : Form k} (ht : Prime T) (hv : degreeOf 2 T=0) :
    (coeffIdeal T).IsPrime := by
  apply Ideal.isPrime_span_singleton_of_prime
  apply Polynomial.prime_C_iff.mp
  rw [←expose_const T hv]
  exact (MulEquiv.prime_iff expose).mpr ht

theorem residue_dvd {T F : Form k} (hv : degreeOf 2 T=0) :
    residue T F = 0 ↔ T ∣ F := by
  change (expose F).map (Ideal.Quotient.mk (coeffIdeal T)) = 0 ↔ T ∣ F
  have hmap : T ∣ F ↔ expose T ∣ expose F := by
    constructor
    · exact map_dvd expose
    · intro h
      simpa only [RingEquiv.symm_apply_apply] using map_dvd expose.symm h
  rw [hmap,expose_const T hv,Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have he : ((expose F).map (Ideal.Quotient.mk (coeffIdeal T))).coeff i =
        (0 : Polynomial (Front k ⧸ coeffIdeal T)).coeff i :=
      congrArg (fun f : Polynomial (Front k ⧸ coeffIdeal T) => f.coeff i) h
    rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem,
      coeffIdeal,Ideal.mem_span_singleton] at he
    exact he
  · intro h
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem,coeffIdeal,
      Ideal.mem_span_singleton]
    exact h i

theorem residue_degree (T F : Form k) : (residue T F).natDegree ≤ degreeOf 2 F :=
  Polynomial.natDegree_map_le.trans_eq (expose_degree F)

theorem residue_pderiv (T F : Form k) :
    residue T (pderiv 2 F) = (residue T F).derivative := by
  change (expose (pderiv 2 F)).map _ = ((expose F).map _).derivative
  rw [expose_pderiv,Polynomial.derivative_map]

theorem partial_degree (i j : Fin 4) (F : Form k) :
    degreeOf i (pderiv j F) ≤ degreeOf i F := by
  apply degreeOf_le_iff.mpr
  intro e he
  have hr := left_ne_zero_of_mul (show
      F.coeff (e+Finsupp.single j 1) * (↑(e j)+1) ≠ 0 by
    rw [←coeff_pderiv]
    exact mem_support_iff.mp he)
  have he' := le_degreeOf_of_mem_support i (mem_support_iff.mpr hr)
  rw [Finsupp.add_apply] at he'
  omega

theorem not_dvd_label_free {T F : Form k} (ht : 0 < degreeOf 3 T)
    (hf : degreeOf 3 F=0) (hn : F ≠ 0) : ¬ T ∣ F := by
  rintro ⟨G,rfl⟩
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hf
  omega

theorem residue_degree_one {T F : Form k} (hv : degreeOf 2 T=0)
    (ht : 0 < degreeOf 3 T) (hf : degreeOf 3 F=0) (hF : degreeOf 2 F=1) :
    (residue T F).natDegree = 1 := by
  apply le_antisymm ((residue_degree T F).trans_eq hF)
  by_contra! hz
  have h₀ := Polynomial.eq_C_of_natDegree_eq_zero (show (residue T F).natDegree=0 by omega)
  have he : pderiv 2 F ≠ 0 := by
    intro he
    have h₁ := congrArg (fun f : Polynomial (Front k) => f.coeff 0) ((expose_pderiv F).symm.trans (congrArg expose he))
    rw [Polynomial.coeff_derivative, Nat.zero_add] at h₁
    have h₁' : (expose F).coeff 1=0 := by simpa using h₁
    have hh : (expose F).natDegree=1 := (expose_degree F).trans hF
    have hn : expose F ≠ 0 := by
      intro e; rw [e,Polynomial.natDegree_zero] at hh; contradiction
    have hn' : (expose F).coeff (expose F).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hn
    rw [hh] at hn'
    exact hn' h₁'
  have h₁ : residue T (pderiv 2 F)=0 := by rw [residue_pderiv,h₀,Polynomial.derivative_C]
  exact not_dvd_label_free ht (Nat.eq_zero_of_le_zero ((partial_degree 3 2 F).trans_eq hf)) he
    ((residue_dvd hv).mp h₁)

end PoleChart

open PoleChart

private theorem side_pow_mul (T B : Form k) (r : ℕ) :
    Rank.side (T^r*B) = r*T^(r-1)*Rank.side T*B + T^r*Rank.side B := by
  simp only [Rank.side,pderiv_mul,pderiv_pow]
  ring

theorem pole_chartJet {P Q T B : Form k} (r : ℕ) (hQ : Q=T^r*B)
    (hv : degreeOf 2 Q=0) :
    ∃ J₀ : Form k, Ray.chartJetFull P Q=T^r*J₀ ∧
      ∀ (A : Type) [CommRing A] (ρ : Form k →+* A), ρ T=0 → 2≤r →
        ρ J₀ = ρ P*ρ B*ρ (pderiv 2 P) := by
  let J₀ := P*B*pderiv 2 P + T^r*(B^2*Rank.side P-P*B*Rank.side B) -
    r*T^(r-1)*P*B^2*Rank.side T
  have hdiff : pderiv 2 Q = 0 := pderiv_eq_zero_of_notMem_vars fun hv' =>
    mem_vars_iff_degreeOf_ne_zero.mp hv' hv
  refine ⟨J₀,?_,?_⟩
  · unfold J₀ Ray.chartJetFull Ray.chartJet
    rw [hdiff,hQ,side_pow_mul,mul_zero,sub_zero]
    ring
  · intro A _ ρ hρ hr
    have hr₁ : r-1 ≠ 0 := by omega
    have hr₀ : r ≠ 0 := by omega
    simp [J₀,hρ,zero_pow hr₁,zero_pow hr₀]

/-- At a simple label pole, differentiating the moving label factor
adds one explicit drift term to the leading numerator. -/
theorem pole_chartJet_simple {P Q T B : Form k} (hQ : Q=T*B)
    (hv : degreeOf 2 Q=0) :
    ∃ J₀ : Form k, Ray.chartJetFull P Q=T*J₀ ∧
      ∀ (A : Type) [CommRing A] (ρ : Form k →+* A), ρ T=0 →
        ρ J₀ = ρ P*ρ B*(ρ (pderiv 2 P)-ρ B*ρ (Rank.side T)) := by
  let J₀ := P*B*pderiv 2 P + T*(B^2*Rank.side P-P*B*Rank.side B) -
    P*B^2*Rank.side T
  have hdiff : pderiv 2 Q=0 := pderiv_eq_zero_of_notMem_vars fun he =>
    mem_vars_iff_degreeOf_ne_zero.mp he hv
  refine ⟨J₀,?_,?_⟩
  · have hl := side_pow_mul T B 1
    simp only [pow_one, Nat.sub_self,pow_zero,Nat.cast_one,one_mul] at hl
    unfold J₀ Ray.chartJetFull Ray.chartJet
    rw [hdiff,hQ,hl,mul_zero,sub_zero]
    ring
  · intro A _ ρ hρ
    simp only [J₀,map_mul,map_add,map_sub,map_pow,hρ,zero_mul,add_zero]
    ring

private theorem derivative_zero_degree {R : Type} [CommRing R] [IsDomain R] [CharP R 2130706433]
    {F : Polynomial R} (hs : F.natDegree<2130706433) (hd : F.derivative=0) :
    F.natDegree=0 := by
  by_contra! hf
  let n := F.natDegree
  have hn : 0<n := Nat.pos_of_ne_zero hf
  have hx : (n:R) ≠ 0 := by
    intro e
    exact hs.not_ge (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ _ _).mp e))
  have hF : F ≠ 0 := by intro h; exact hf (by simp [h])
  have he := congrArg (fun f : Polynomial R => f.coeff (n-1)) hd
  rw [Polynomial.coeff_derivative,Polynomial.coeff_zero,show n-1+1=n by omega] at he
  have hn' : ((n-1:ℕ):R)+1 = (n:R) := by
    rw [←Nat.cast_succ]
    congr 1
    omega
  have hh : F.coeff n ≠ 0 := by
    change F.coeff F.natDegree ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hF
  rw [hn'] at he
  exact mul_ne_zero hh hx he

/-- A genuine label pole is incompatible with an odd-degree cubic coefficient
when the squared-slope mixed term is absent and the leading coefficient is
constant in the velocity variable. -/
theorem no_label_prime [CharP k 2130706433]
    {P Q T B : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)} {r : ℕ}
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hE : degreeOf 2 (part H 0 2)=0)
    (hC : degreeOf 2 (part H 3 0)=1) (hU : part H 2 1=0)
    (hP : degreeOf 2 P<2130706433) (hq : degreeOf 2 Q=0)
    (hT : Prime T) (hTV : degreeOf 2 T=0) (hTL : 0<degreeOf 3 T)
    (hr : 0<r) (hQ : Q=T^r*B) (hp : ¬T∣P) (hb : ¬T∣B) : False := by
  letI : (coeffIdeal T).IsPrime := prime_coeffIdeal hT hTV
  let R := Front k ⧸ coeffIdeal T
  let ι : k →+* R := (Ideal.Quotient.mk (coeffIdeal T)).comp C
  letI : CharP R 2130706433 := charP_of_injective_ringHom ι.injective 2130706433
  letI : IsDomain R := inferInstanceAs (IsDomain (Front k ⧸ coeffIdeal T))
  let ρ : Form k →+* Polynomial R := residue T
  have hz : ρ T = 0 := (residue_dvd hTV).mpr dvd_rfl
  have hp' : ρ P ≠ 0 := fun e => hp ((residue_dvd hTV).mp e)
  have hb' : ρ B ≠ 0 := fun e => hb ((residue_dvd hTV).mp e)
  have he' : ρ (part H 0 2) ≠ 0 := fun e =>
    not_dvd_label_free hTL (part_free _ _ _) (part_ne hw hH) ((residue_dvd hTV).mp e)
  have hc' : (ρ (part H 3 0)).natDegree=1 :=
    residue_degree_one hTV hTL (part_free _ _ _) hC
  have hc₀ : ρ (part H 3 0) ≠ 0 := by
    intro e
    have hv' := congrArg (fun F : Polynomial R => F.natDegree) e
    exact Nat.zero_ne_one (hv'.symm.trans hc')
  have htwo : (2 : Polynomial R) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (Polynomial R) 2130706433 2).mp (by decide))
  have hfour : (4 : Polynomial R) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (Polynomial R) 2130706433 4).mp (by decide))
  obtain ⟨J₀,hJ,hred⟩ := pole_chartJet (P:=P) r hQ hq
  have hCleared := h.cleared_eq_zero hw
  simp only [cleared,hU,zero_mul,zero_add] at hCleared
  have hCleared' : part H 0 2 * (Ray.chartJetFull P Q)^2 +
      (part H 1 1*P+part H 0 1*Q)*Q^2*Ray.chartJetFull P Q+
      (part H 3 0*P^3+part H 2 0*P^2*Q+part H 1 0*P*Q^2+part H 0 0*Q^3)*Q^3=0 := by
    linear_combination hCleared
  obtain ⟨n,U,hn,hJ₀,hU⟩  := pole_balanced (K:=Polynomial R) ρ hT hz hr hQ hJ hp' hb' he' hc₀ htwo hfour hCleared'
  have hUd : ρ U ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hU
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hfour he') hc₀)
      (pow_ne_zero _ hp')) (pow_ne_zero _ hb')) hU.symm
  have hz' := hred (Polynomial R) ρ hz (show 2≤r by omega)
  rw [hJ₀] at hz'
  have hpderiv := (mul_eq_zero.mp hz'.symm).resolve_left (mul_ne_zero hp' hb')
  rw [residue_pderiv] at hpderiv
  have hpdeg : (ρ P).natDegree=0 := derivative_zero_degree ((residue_degree T P).trans_lt hP) hpderiv
  have hedeg : (ρ (part H 0 2)).natDegree=0 := Nat.eq_zero_of_le_zero ((residue_degree _ _).trans_eq hE)
  have hbdeg : (ρ B).natDegree=0 := by
    have hBn : B ≠ 0 := fun e => hb' (by show residue T B=0; simp [e])
    have hQdeg : degreeOf 2 (T^r*B)=0 := hQ ▸ hq
    rw [degreeOf_mul_eq (pow_ne_zero _ hT.ne_zero) hBn,degreeOf_pow_eq _ _ _ hT.ne_zero,hTV,mul_zero,zero_add] at hQdeg
    exact Nat.eq_zero_of_le_zero ((residue_degree _ _).trans_eq hQdeg)
  have hDeg := congrArg Polynomial.natDegree hU
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_neg,
    Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hfour he') hc₀) (pow_ne_zero _ hp')) (pow_ne_zero _ hb'),
    Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hfour he') hc₀) (pow_ne_zero _ hp'),
    Polynomial.natDegree_mul (mul_ne_zero hfour he') hc₀,
    Polynomial.natDegree_mul hfour he',
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,hpdeg,hbdeg,hedeg,hc',Polynomial.natDegree_ofNat] at hDeg
  omega

end
section
variable {k : Type} [Field k]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace PoleInfinity

abbrev Layer (k : Type) [Field k] := MvPolynomial {i : Fin 4 // i ≠ 3} k

def exposeLabel : Form k ≃+* Polynomial (Layer k) :=
  (renameEquiv k (Equiv.optionSubtypeNe (3 : Fin 4)).symm).toRingEquiv.trans
    (optionEquivLeft k {i : Fin 4 // i ≠ 3}).toRingEquiv

theorem exposeLabel_degree (F : Form k) : (exposeLabel F).natDegree=degreeOf 3 F :=
  (degreeOf_eq_natDegree 3 F).symm

theorem exposeLabel_const (F : Form k) (h : degreeOf 3 F=0) :
    exposeLabel F=Polynomial.C ((exposeLabel F).coeff 0) :=
  Polynomial.eq_C_of_natDegree_eq_zero ((exposeLabel_degree F).trans h)

theorem coefficient_bound (F : Form k) (n : ℕ) (i : {i : Fin 4 // i ≠ 3}) :
    degreeOf i ((exposeLabel F).coeff n) ≤ degreeOf i.val F := by
  apply degreeOf_le_iff.mpr
  intro e he
  change e ∈ (((optionEquivLeft k {i : Fin 4 // i ≠ 3})
    (rename (Equiv.optionSubtypeNe (3 : Fin 4)).symm F)).coeff n).support at he
  have hs := (mem_support_coeff_optionEquivLeft (f:=rename
    (Equiv.optionSubtypeNe (3 : Fin 4)).symm F) (i:=n) (m:=e)).mp he
  have hd := le_degreeOf_of_mem_support (some i) hs
  have hrename : degreeOf ((Equiv.optionSubtypeNe (3 : Fin 4)).symm i.val)
      (rename (Equiv.optionSubtypeNe (3 : Fin 4)).symm F) = degreeOf i.val F :=
    degreeOf_rename_of_injective (Equiv.optionSubtypeNe (3 : Fin 4)).symm.injective i.val
  have hi : (Equiv.optionSubtypeNe (3 : Fin 4)).symm i.val = some i := by
    simp [Equiv.optionSubtypeNe_symm_apply,i.property]
  rw [hi] at hrename
  rw [hrename] at hd
  simpa only [Finsupp.optionElim_apply_some] using hd

theorem free_coeff_degree (F : Form k) (h : degreeOf 3 F=0) (i : {i : Fin 4 // i ≠ 3}) :
    degreeOf i ((exposeLabel F).coeff 0) = degreeOf i.val F := by
  let back : Layer k →ₐ[k] Form k := rename Subtype.val
  have he : exposeLabel.toRingHom.comp back.toRingHom = Polynomial.C := by
    ext j
    · simp [exposeLabel,back]
    · simp [exposeLabel,back,Equiv.optionSubtypeNe_symm_apply,j.property]
  have hf : back ((exposeLabel F).coeff 0)=F := exposeLabel.injective <|
    (DFunLike.congr_fun he ((exposeLabel F).coeff 0)).trans (exposeLabel_const F h).symm
  have hd : degreeOf i.val (back ((exposeLabel F).coeff 0)) = degreeOf i ((exposeLabel F).coeff 0) :=
    degreeOf_rename_of_injective Subtype.val_injective i
  rw [hf] at hd
  exact hd.symm

theorem top_partial (F : Form k) (n : ℕ) (i : {i : Fin 4 // i ≠ 3}) :
    (exposeLabel (pderiv i.val F)).coeff n = pderiv i ((exposeLabel F).coeff n) := by
  let τ := (Equiv.optionSubtypeNe (3 : Fin 4)).symm
  have hi : τ i.val=some i := by simp [τ,Equiv.optionSubtypeNe_symm_apply,i.property]
  have hp : pderiv (some i) (rename τ F)=rename τ (pderiv i.val F) := by
    rw [←hi]
    exact pderiv_rename τ.injective i.val F
  ext e
  change (((optionEquivLeft k _) (rename τ (pderiv i.val F))).coeff n).coeff e =
    (pderiv i (((optionEquivLeft k _) (rename τ F)).coeff n)).coeff e
  rw [←hp,optionEquivLeft_coeff_coeff,coeff_pderiv,coeff_pderiv,optionEquivLeft_coeff_coeff]
  have hsum : e.optionElim n + Finsupp.single (some i) 1 = (e+Finsupp.single i 1).optionElim n := by
    ext o
    cases o <;> simp [Finsupp.single_apply]
  rw [hsum,Finsupp.optionElim_apply_some]

private theorem no_derivative_pos [CharP k 2130706433] {F : Layer k}
    {i : {i : Fin 4 // i ≠ 3}} (hp : degreeOf i F<2130706433)
    (h : pderiv i F=0) : degreeOf i F=0 := by
  by_contra! hd
  have hF : F ≠ 0 := fun e => hd (by simp [e])
  obtain ⟨m,hm,hn⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hF) (fun m => m i)
  rw [←degreeOf_eq_sup] at hn
  have hn' : 1≤m i := by omega
  let e := m-Finsupp.single i 1
  have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn')
  have hN : e i+1=m i := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same]
      using congrArg (fun w : {i : Fin 4 // i ≠ 3} →₀ ℕ => w i) he
  have hc : (m i:k) ≠ 0 := by
    intro hx
    have ht := Nat.le_of_dvd (show 0<m i by omega) ((CharP.cast_eq_zero_iff _ _ _).mp hx)
    omega
  have hc' := congrArg (fun p : Layer k => p.coeff e) h
  change (pderiv i F).coeff e=0 at hc'
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e i).succ=m i by omega] at hc'
  exact mul_ne_zero (mem_support_iff.mp hm) hc hc'

theorem side_degree (F : Form k) : degreeOf 3 (Rank.side F) ≤ degreeOf 3 F := by
  refine (degreeOf_add_le ..).trans (max_le (PoleChart.partial_degree 3 0 F) ((degreeOf_mul_le ..).trans ?_))
  simp only [degreeOf_X,show (3:Fin 4)≠2 by decide,if_false,zero_add]
  exact PoleChart.partial_degree 3 1 F

private theorem completed_square {A : Type} [CommRing A]
    {e j a b p q c d f g : A}
    (h : e*j^2+(a*p*q+b*q^2)*q*j+(c*p^3+d*p^2*q+f*p*q^2+g*q^3)*q^3=0) :
    (2*e*j+(a*p+b*q)*q^2)^2 =
      (-4*e*c*p^3+((a*p+b*q)^2*q-4*e*(d*p^2*q+f*p*q^2+g*q^3)))*q^3 := by
  linear_combination 4*e*h

end PoleInfinity

open PoleInfinity Polynomial in
/-- A denominator independent of the label rules out a pole at infinity
when the remaining cubic coefficient is linear in the velocity. -/
theorem no_label_infinity [CharP k 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : MvPolynomial.degreeOf 3 H=2) (hE : MvPolynomial.degreeOf 2 (part H 0 2)=0)
    (hC : MvPolynomial.degreeOf 2 (part H 3 0)=1) (hU : part H 2 1=0)
    (hP : MvPolynomial.degreeOf 2 P<2130706433) (hq : MvPolynomial.degreeOf 2 Q=0)
    (hqL : MvPolynomial.degreeOf 3 Q=0) (hQ : Q≠0) : MvPolynomial.degreeOf 3 P=0 := by
  classical
  by_contra! hpL
  let p := exposeLabel P
  let q := exposeLabel Q
  let j := exposeLabel (Ray.chartJetFull P Q)
  let a (i j : ℕ) := exposeLabel (part H i j)
  let e := a 0 2
  let c := a 3 0
  let r := p.natDegree
  let V := Layer k
  have hr : 0<r := by dsimp [r,p]; rw [exposeLabel_degree]; exact Nat.pos_of_ne_zero hpL
  have hp : p≠0 := by
    intro hz
    have hr₀ : p.natDegree=0 := by rw [hz,natDegree_zero]
    exact hr.ne' hr₀
  have hqn : q≠0 := fun he => hQ (exposeLabel.injective (he.trans (map_zero _).symm))
  have hq₀ : q.natDegree=0 := (exposeLabel_degree Q).trans hqL
  have ha (i j : ℕ) : (a i j).natDegree=0 := (exposeLabel_degree _).trans (part_free _ _ _)
  have hen : e≠0 := fun he => part_ne hw hH (exposeLabel.injective (he.trans (map_zero _).symm))
  have hcn : c≠0 := by
    intro he
    have hz := exposeLabel.injective (he.trans (map_zero _).symm)
    rw [hz,degreeOf_zero] at hC
    contradiction
  let L := a 1 1*p+a 0 1*q
  let M := a 2 0*p^2*q+a 1 0*p*q^2+a 0 0*q^3
  let Z := 2*e*j+L*q^2
  let Y := -4*e*c*p^3
  let N := L^2*q-4*e*M
  let F := Y+N
  have hL : L.natDegree≤r := by
    refine (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_))
    · rw [ha,zero_add]
    · rw [ha,hq₀,add_zero]; exact hr.le
  have hM : M.natDegree≤2*r := by
    refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_mul_le ..) _).trans (by rw [ha,natDegree_pow,hq₀]; omega))
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_mul_le ..) _).trans (by rw [ha,natDegree_pow,hq₀]; omega))
    · exact (natDegree_mul_le ..).trans (by rw [ha,natDegree_pow,hq₀]; omega)
  have hYpos : (-4 : V[X])≠0 := by
    rw [neg_ne_zero]
    simpa using (mt (CharP.cast_eq_zero_iff (V[X]) 2130706433 4).mp (by decide))
  have hY : Y.natDegree=3*r := by
    unfold Y
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hYpos hen) hcn) (pow_ne_zero _ hp),
      natDegree_mul (mul_ne_zero hYpos hen) hcn,natDegree_mul hYpos hen,
      natDegree_neg,natDegree_ofNat,show e.natDegree=0 from ha _ _,show c.natDegree=0 from ha _ _,natDegree_pow]
    omega
  have hN : N.natDegree≤2*r := by
    refine (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_))
    · rw [natDegree_pow,hq₀,add_zero]; omega
    · exact (Nat.add_le_add_right (natDegree_mul_le ..) _).trans (by rw [natDegree_ofNat,show e.natDegree=0 from ha _ _]; omega)
  have hFN : N.natDegree<Y.natDegree := by omega
  have hF : F.natDegree=3*r := (natDegree_add_eq_left_of_natDegree_lt hFN).trans hY
  have hZ : Z^2=F*q^3 := by
    have he := congrArg exposeLabel (h.cleared_eq_zero hw)
    simp only [cleared,hU,zero_mul,zero_add,map_mul,map_add,map_pow,map_zero] at he
    change e*j^2+(a 1 1*p*q+a 0 1*q^2)*q*j+
      (c*p^3+a 2 0*p^2*q+a 1 0*p*q^2+a 0 0*q^3)*q^3=0 at he
    exact completed_square he
  have hFn : F≠0 := by intro hx; rw [hx,natDegree_zero] at hF; omega
  have hZdeg := congrArg natDegree hZ
  rw [natDegree_pow,natDegree_mul hFn (pow_ne_zero _ hqn),hF,natDegree_pow,hq₀] at hZdeg
  let D := exposeLabel (pderiv 2 P)
  let X₀ := exposeLabel (Rank.side P)
  let X₁ := exposeLabel (Rank.side Q)
  have hX₀ : X₀.natDegree≤r := by dsimp [X₀,r,p]; rw [exposeLabel_degree,exposeLabel_degree]; exact side_degree P
  have hX₁ : X₁.natDegree=0 := Nat.eq_zero_of_le_zero (((exposeLabel_degree _).le.trans (side_degree Q)).trans_eq hqL)
  have hD : D.natDegree≤r := by dsimp [D,r,p]; rw [exposeLabel_degree,exposeLabel_degree]; exact PoleChart.partial_degree 3 2 P
  have hDQ : pderiv 2 Q=0 := pderiv_eq_zero_of_notMem_vars fun e => mem_vars_iff_degreeOf_ne_zero.mp e hq
  have hj : j=q^2*X₀+p*q*D-p*q*X₁ := by
    simp only [j,Ray.chartJetFull,Ray.chartJet,hDQ,mul_zero,sub_zero,map_sub,map_mul,map_add,map_pow,p,q,D,X₀,X₁]
  let Rest := 2*e*(q^2*X₀-p*q*X₁)+L*q^2
  have hZ' : Z=2*e*p*q*D+Rest := by unfold Z Rest; rw [hj]; ring
  have hRest : Rest.natDegree≤r := by
    have hA : (2*e : V[X]).natDegree≤0 := (natDegree_mul_le ..).trans (by rw [natDegree_ofNat,show e.natDegree=0 from ha _ _])
    have h₁ : (q^2*X₀).natDegree≤r := (natDegree_mul_le ..).trans (by rw [natDegree_pow,hq₀]; omega)
    have h₂ : (p*q*X₁).natDegree≤r := (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_mul_le ..) _).trans (by rw [hq₀,hX₁]; omega))
    exact (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans
      ((Nat.add_le_add hA ((natDegree_sub_le ..).trans (max_le h₁ h₂))).trans (by omega)))
      ((natDegree_mul_le ..).trans (by rw [natDegree_pow,hq₀]; omega)))
  have hDcoeff : D.coeff r=0 := by
    by_contra! hn
    have hd : D.natDegree=r := hD.antisymm (le_natDegree_of_ne_zero hn)
    have hDn : D≠0 := by intro he; exact hn (by simp [he])
    have h2 : (2 : V[X])≠0 := by simpa using (mt (CharP.cast_eq_zero_iff (V[X]) 2130706433 2).mp (by decide))
    have ht : (2*e*p*q*D).natDegree=2*r := by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hen) hp) hqn) hDn,
        natDegree_mul (mul_ne_zero (mul_ne_zero h2 hen) hp) hqn,natDegree_mul (mul_ne_zero h2 hen) hp,
        natDegree_mul h2 hen,natDegree_ofNat,show e.natDegree=0 from ha _ _,hq₀,hd]
      omega
    rw [hZ',natDegree_add_eq_left_of_natDegree_lt (hRest.trans_lt (by omega)),ht] at hZdeg
    omega
  let i : {i : Fin 4 // i ≠ 3} := ⟨2,by decide⟩
  have hpD : pderiv i p.leadingCoeff=0 := by
    rw [←coeff_natDegree,←top_partial P r i]
    exact hDcoeff
  have hPc : MvPolynomial.degreeOf i p.leadingCoeff=0 := no_derivative_pos
    ((by rw [←coeff_natDegree]; exact (coefficient_bound P r i).trans_lt hP)) hpD
  have hQv : MvPolynomial.degreeOf i q.leadingCoeff=0 := by
    rw [←coeff_natDegree,hq₀,free_coeff_degree Q hqL]; exact hq
  have hEv : MvPolynomial.degreeOf i e.leadingCoeff=0 := by
    rw [←coeff_natDegree,show e.natDegree=0 from ha _ _,free_coeff_degree _ (part_free _ _ _)]; exact hE
  have hCv : MvPolynomial.degreeOf i c.leadingCoeff=1 := by
    rw [←coeff_natDegree,show c.natDegree=0 from ha _ _,free_coeff_degree _ (part_free _ _ _)]; exact hC
  have hTop : Z.leadingCoeff^2=(-4)*e.leadingCoeff*c.leadingCoeff*p.leadingCoeff^3*q.leadingCoeff^3 := by
    have hn := congrArg leadingCoeff hZ
    rw [leadingCoeff_pow,leadingCoeff_mul,leadingCoeff_pow] at hn
    change Z.leadingCoeff^2=(Y+N).leadingCoeff*q.leadingCoeff^3 at hn
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hFN)] at hn
    have h4 : (4 : V[X]).leadingCoeff = (4 : V) := by
      have hc : (4 : V[X])=Polynomial.C (4:V) := (map_natCast Polynomial.C 4).symm
      rw [hc,leadingCoeff_C]
    simpa only [Y,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_neg,h4] using hn
  have hZn : Z.leadingCoeff ≠ 0 := by
    intro e₀
    have htop := hTop
    rw [e₀,zero_pow (by decide : 2 ≠ 0)] at htop
    have h4 : (-4:V) ≠ 0 := by
      rw [neg_ne_zero]
      simpa using (mt (CharP.cast_eq_zero_iff V 2130706433 4).mp (by decide))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (leadingCoeff_ne_zero.mpr hen))
      (leadingCoeff_ne_zero.mpr hcn)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hqn)) htop.symm
  have h4 : (-4:V) ≠ 0 := by
    rw [neg_ne_zero]
    simpa using (mt (CharP.cast_eq_zero_iff V 2130706433 4).mp (by decide))
  have hd := congrArg (MvPolynomial.degreeOf i) hTop
  rw [degreeOf_pow_eq _ _ _ hZn,
    degreeOf_mul_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (leadingCoeff_ne_zero.mpr hen))
      (leadingCoeff_ne_zero.mpr hcn)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hqn)),
    degreeOf_mul_eq (mul_ne_zero (mul_ne_zero h4 (leadingCoeff_ne_zero.mpr hen))
      (leadingCoeff_ne_zero.mpr hcn)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)),
    degreeOf_mul_eq (mul_ne_zero h4 (leadingCoeff_ne_zero.mpr hen)) (leadingCoeff_ne_zero.mpr hcn),
    degreeOf_mul_eq h4 (leadingCoeff_ne_zero.mpr hen),
    degreeOf_pow_eq _ _ _ (leadingCoeff_ne_zero.mpr hp),degreeOf_pow_eq _ _ _ (leadingCoeff_ne_zero.mpr hqn),
    hPc,hQv,hEv,hCv] at hd
  have h₀ : MvPolynomial.degreeOf i (-4:V)=0 := by
    have hc : (-4:V)=MvPolynomial.C (-4:k) := by
      rw [map_neg]
      congr 1
    rw [hc,degreeOf_C]
  omega

end
end Aster71.Plane.QuadTaylor.FormalFlow
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial

variable {k : Type} [Field k]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}

theorem scale_chartJet (G P Q : Form k) :
    Ray.chartJetFull (G*P) (G*Q)=G^3*Ray.chartJetFull P Q := by
  simp only [Ray.chartJetFull,Ray.chartJet,Rank.side,pderiv_mul]
  ring

theorem cancel_common (G P Q : Form k) (h : FormalFlow (G*P) (G*Q) H) :
    FormalFlow P Q H := by
  obtain ⟨K,hK,ι,x,y,v,s,hi,hq,he⟩ := h
  let ev := eval₂Hom ι ![x,y,v,s]
  change ev (G*Q) ≠ 0 at hq
  rw [map_mul] at hq
  have hG := left_ne_zero_of_mul hq
  have hq' := right_ne_zero_of_mul hq
  refine ⟨K,hK,ι,x,y,v,s,hi,hq',?_⟩
  change eval₂Hom (Polynomial.eval₂RingHom ι x)
    ![y,v,ev P/ev Q,ev (Ray.chartJetFull P Q)/(ev Q)^3] H=0
  change eval₂Hom (Polynomial.eval₂RingHom ι x)
    ![y,v,ev (G*P)/ev (G*Q),ev (Ray.chartJetFull (G*P) (G*Q))/(ev (G*Q))^3] H=0 at he
  rwa [scale_chartJet,map_mul,map_mul,map_mul,map_pow,mul_pow,
    mul_div_mul_left _ _ hG,mul_div_mul_left _ _ (pow_ne_zero _ hG)] at he

private theorem label_prime (F : Form k) (hF : 0 < degreeOf 3 F) :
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

theorem no_label_denominator [CharP k 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hE : degreeOf 2 (part H 0 2)=0)
    (hC : degreeOf 2 (part H 3 0)=1) (hU : part H 2 1=0)
    (hP : degreeOf 2 P<2130706433) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hrel : IsRelPrime P Q) : degreeOf 3 Q=0 := by
  by_contra! hz
  obtain ⟨T,hT,⟨B,hB⟩,ht⟩ := label_prime Q (Nat.pos_of_ne_zero hz)
  have hB' : B ≠ 0 := right_ne_zero_of_mul (hB ▸ hQ)
  have htV : degreeOf 2 T=0 := by rw [hB,degreeOf_mul_eq hT.ne_zero hB'] at hq; omega
  have hf : FiniteMultiplicity T Q := by
    refine ⟨degreeOf 3 Q,?_⟩
    rintro ⟨V,hv⟩
    have hV : V ≠ 0 := right_ne_zero_of_mul (hv ▸ hQ)
    have hd := congrArg (degreeOf 3) hv
    rw [degreeOf_mul_eq (pow_ne_zero _ hT.ne_zero) hV,degreeOf_pow_eq _ _ _ hT.ne_zero] at hd
    have hlow := Nat.mul_le_mul_left (degreeOf 3 Q+1) (show 1≤degreeOf 3 T by omega)
    omega
  obtain ⟨G,hG,hGn⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hr : 0<multiplicity T Q := Nat.pos_of_ne_zero ((multiplicity_ne_zero hf).mpr ⟨B,hB⟩)
  have hp : ¬T ∣ P := fun hp => hT.not_unit (hrel hp ⟨B,hB⟩)
  exact no_label_prime h hw hH hE hC hU hP hq hT htV ht hr hG hp hGn

theorem peel_label_denominator [CharP k 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hE : degreeOf 2 (part H 0 2)=0)
    (hC : degreeOf 2 (part H 3 0)=1) (hU : part H 2 1=0)
    (hP : degreeOf 2 P<2130706433) (hq : degreeOf 2 Q=0) (hQ : Q≠0) :
    ∃ G P' Q' : Form k, P=G*P' ∧ Q=G*Q' ∧ FormalFlow P' Q' H ∧
      degreeOf 2 P'<2130706433 ∧ degreeOf 2 Q'=0 ∧ degreeOf 3 Q'=0 ∧ Q'≠0 := by
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨P',Q',hp',hq',hG⟩ := extract_gcd P Q
  have hrel : IsRelPrime P' Q' := gcd_isUnit_iff_isRelPrime.mp hG
  have hn : gcd P Q*Q' ≠ 0 := hq' ▸ hQ
  have hG' := left_ne_zero_of_mul hn
  have hQ' := right_ne_zero_of_mul hn
  have h' : FormalFlow P' Q' H := by
    apply cancel_common (gcd P Q)
    convert h using 1
    · exact hp'.symm
    · exact hq'.symm
  have hPv : degreeOf 2 P'<2130706433 := by
    by_cases hP' : P'=0
    · simp [hP']
    · rw [hp',degreeOf_mul_eq hG' hP'] at hP
      omega
  have hQv : degreeOf 2 Q'=0 := by rw [hq',degreeOf_mul_eq hG' hQ'] at hq; omega
  exact ⟨_,P',Q',hp',hq',h',hPv,hQv,no_label_denominator h' hw hH hE hC hU hPv hQv hQ' hrel,hQ'⟩

end Aster71.Plane.QuadTaylor.FormalFlow
