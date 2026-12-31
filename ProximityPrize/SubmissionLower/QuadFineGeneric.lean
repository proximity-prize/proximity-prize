import ProximityPrize.SubmissionLower.QuadFirstCount
import ProximityPrize.SubmissionLower.RegularPoint
import ProximityPrize.SubmissionLower.Bivariate
import Mathlib.Algebra.Polynomial.BigOperators
import ProximityPrize.SubmissionLower.QuadFineClash
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
set_option maxHeartbeats 700000
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

theorem descend_sum {N Q : K[X]} (A B D : K) {t : L}
    (ht : t≠0) (he : ι₀ N=(cc D+cc A*t+cc B*t⁻¹)*ι₀ Q) :
    N*(t.num*t.denom)=(C D*(t.num*t.denom)+C A*t.num^2+C B*t.denom^2)*Q := by
  apply RatFunc.algebraMap_injective K
  have hn := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero ht)
  have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero t)
  simp only [map_mul,map_add,map_pow,RatFunc.algebraMap_C]
  rw [he]
  have h₁ : t * ι₀ t.denom=ι₀ t.num := by
    exact (eq_div_iff hd).mp (RatFunc.num_div_denom t).symm
  have h₂ : t⁻¹ * ι₀ t.num=ι₀ t.denom := by rw [←h₁,inv_mul_cancel_left₀ ht]
  linear_combination (cc A*ι₀ Q*ι₀ t.num)*h₁ + (cc B*ι₀ Q*ι₀ t.denom)*h₂

theorem descend_dif {N Y Q : K[X]} (A B w : K) {t : L}
    (ht : t≠0) (he : ι₀ Y=(ι₀ N-cc w*ι₀ Q)*(cc A*t-cc B*t⁻¹)*(ι₀ Q)^2) :
    Y*(t.num*t.denom)=(N-C w*Q)*(C A*t.num^2-C B*t.denom^2)*Q^2 := by
  apply RatFunc.algebraMap_injective K
  have hn := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero ht)
  have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero t)
  simp only [map_mul,map_sub,map_pow,RatFunc.algebraMap_C]
  have h₁ : t * ι₀ t.denom=ι₀ t.num := by
    exact ((div_eq_iff hd).mp (RatFunc.num_div_denom t)).symm
  have h₂ : t⁻¹ * ι₀ t.num=ι₀ t.denom := by rw [←h₁,inv_mul_cancel_left₀ ht]
  rw [he]
  linear_combination ((ι₀ N-cc w*ι₀ Q)*(ι₀ Q)^2*cc A*ι₀ t.num)*h₁ -
    ((ι₀ N-cc w*ι₀ Q)*(ι₀ Q)^2*cc B*ι₀ t.denom)*h₂

theorem denominator {N Q : K[X]} (A B D : K) {t : L}
    (ht : t≠0) (he : ι₀ N=(cc D+cc A*t+cc B*t⁻¹)*ι₀ Q)
    (ha : A≠0) (hb : B≠0) : t.num ∣ Q ∧ t.denom ∣ Q := by
  have h := descend_sum A B D ht he
  have hc := RatFunc.isCoprime_num_denom t
  constructor
  · apply IsCoprime.dvd_of_dvd_mul_left (hc.pow_right (n:=2))
    have hf : C B*C B⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ hb,map_one]
    refine ⟨C B⁻¹*(N*t.denom-(C D*t.denom+C A*t.num)*Q),?_⟩
    linear_combination -C B⁻¹*h - (t.denom^2*Q)*hf
  · apply IsCoprime.dvd_of_dvd_mul_left (hc.symm.pow_right (n:=2))
    have hf : C A*C A⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ ha,map_one]
    refine ⟨C A⁻¹*(N*t.num-(C D*t.num+C B*t.denom)*Q),?_⟩
    linear_combination -C A⁻¹*h - (t.num^2*Q)*hf

theorem scale_fraction {t : L} {s : K}
    (hn : t.num.eval s ≠0) (hd : t.denom.eval s ≠0)
    (hnum : t.num.natDegree ≤ 359) (hden : t.denom.natDegree ≤ 359) :
    let u := t.num.eval s/t.denom.eval s
    let l := t/cc u
    l.num.natDegree ≤ 359 ∧ l.denom.natDegree ≤ 359 ∧
    ∃ A B : K[X], A.natDegree ≤ 359 ∧ B.natDegree ≤ 359 ∧ A.eval s≠0 ∧
      A.eval s=B.eval s ∧ l = ι₀ A/ι₀ B := by
  let u := t.num.eval s/t.denom.eval s
  have hu : u≠0 := div_ne_zero hn hd
  let A := t.num
  let B := t.denom*C u
  have hA : A.eval s≠0 := hn
  have hB : A.eval s=B.eval s := by
    simp only [A,B,u,eval_mul,eval_C]
    field_simp
  have ha : A.natDegree ≤359 := hnum
  have hb : B.natDegree ≤359 := (natDegree_mul_le ..).trans (by rw [natDegree_C,add_zero]; exact hden)
  have hna : A≠0 := fun h => hA (by rw [h,eval_zero])
  have hnb : B≠0 := mul_ne_zero (RatFunc.denom_ne_zero _) (C_ne_zero.mpr hu)
  have ht : t/cc u=ι₀ A/ι₀ B := by
    unfold A B
    rw [map_mul,RatFunc.algebraMap_C,←div_div, RatFunc.num_div_denom]
  refine ⟨?_,?_,A,B,ha,hb,hA,hB,ht⟩
  · change (t/cc u).num.natDegree≤359
    rw [ht]
    exact (natDegree_le_of_dvd (RatFunc.num_div_dvd A hnb) hna).trans ha
  · change (t/cc u).denom.natDegree≤359
    rw [ht]
    exact (natDegree_le_of_dvd (RatFunc.denom_div_dvd A B) hnb).trans hb

end Fine

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

variable {c : Coef K[X]} {s : K}

structure Orbit (p : Point c) (s : K) where
  D : K[X]
  N : L[X]
  Y : L[X]
  reg : D.eval s ≠ 0
  bound : D.natDegree ≤ 359
  vary : ∀ W : K[X], N≠W.map RatFunc.C
  contact : ∀ x : K, ∃ U V : K[X],
    ι₀ U=N.eval (cc x)*ι₀ D ∧
    ι₀ V=Y.eval (cc x)*(ι₀ D)^3 ∧
    U.eval s=p.N.eval x*D.eval s ∧
    V.eval s=p.Y.eval x*(D.eval s)^3
  honest : ∃ J, ((normal c).map (mapRingHom RatFunc.C)).eqn 1 N J ∧
      Y = ((normal c).map (mapRingHom RatFunc.C)).spectral 1 N J

def Uses {p : Point c} (o : Orbit p s) (r : Roots c) (A B : K[X]) (t : L) : Prop :=
    o.N = r.D.map RatFunc.C + A.map RatFunc.C*C t + B.map RatFunc.C*C t⁻¹ ∧
    o.Y = (o.N-r.w.map RatFunc.C)*(A.map RatFunc.C*C t-B.map RatFunc.C*C t⁻¹)


theorem orbit_clear {p : Point c} (o : Orbit p s) (r : Roots c) {A B : K[X]} {t : L} (h : Uses o r A B t) (ht : t≠0) (x : K) :
    ∃ U V : K[X], U.eval s=p.N.eval x*o.D.eval s ∧ V.eval s=p.Y.eval x*(o.D.eval s)^3 ∧
      ι₀ U=(cc (r.D.eval x)+cc (A.eval x)*t+cc (B.eval x)*t⁻¹)*ι₀ o.D ∧
      ι₀ V=(ι₀ U-cc (r.w.eval x)*ι₀ o.D)*(cc (A.eval x)*t-cc (B.eval x)*t⁻¹)*(ι₀ o.D)^2 := by
  obtain ⟨U,V,hU,hV,hu,hv⟩ := o.contact x
  refine ⟨U,V,hu,hv,?_,?_⟩
  · rw [hU,h.1]
    simp only [eval_add,eval_mul,eval_C,eval_map_apply]
  rw [hV,hU,h.2]
  simp only [eval_sub,eval_mul,eval_C,eval_map_apply]
  ring

theorem orbit_divides {p : Point c} (o : Orbit p s) (r : Roots c) {A B : K[X]} {t : L} [Infinite K] (h : Uses o r A B t) (ht : t≠0) (hg : A*B=r.g) :
    t.num ∣ o.D ∧ t.denom ∣ o.D := by
  obtain ⟨x,hx⟩ : ∃ x, r.g.eval x≠0 := by
    by_contra! hn
    apply r.ne
    exact Polynomial.funext fun t => by rw [hn,eval_zero]
  rw [←hg,eval_mul] at hx
  obtain ⟨U,_,_,_,hu,_⟩ := orbit_clear o r h ht x
  exact denominator _ _ _ ht hu (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

theorem orbit_specialize {p : Point c} (o : Orbit p s) (r : Roots c) {A B : K[X]} {t : L} [Infinite K] (h : Uses o r A B t) (ht : t≠0) (hg : A*B=r.g) :
    let u := t.num.eval s/t.denom.eval s
    t.num.eval s ≠ 0 ∧ t.denom.eval s ≠ 0 ∧
      factors r.w r.D r.g p.N p.Y (A*C u) (B*C u⁻¹) := by
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := orbit_divides o r h ht hg
  have hn : t.num.eval s ≠ 0 :=
    left_ne_zero_of_mul (show t.num.eval s * U.eval s≠0 by rw [←eval_mul,←hU];exact o.reg)
  have hd : t.denom.eval s ≠ 0 :=
    left_ne_zero_of_mul (show t.denom.eval s * V.eval s≠0 by rw [←eval_mul,←hV];exact o.reg)
  let u := t.num.eval s/t.denom.eval s
  have hu : u≠0 := div_ne_zero hn hd
  have hu' : C u*C u⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ hu,map_one]
  refine ⟨hn,hd,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,hu',mul_one,hg]
  · apply Polynomial.funext
    intro x
    obtain ⟨U₀,V₀,hN,_,hn',_⟩ := orbit_clear o r h ht x
    have hh := congrArg (eval s) (descend_sum _ _ _ ht hn')
    simp only [eval_mul,eval_pow,eval_add,eval_C,hN] at hh ⊢
    have hD := o.reg
    field_simp
    exact mul_right_cancel₀ hD (by linear_combination hh)
  · apply Polynomial.funext
    intro x
    obtain ⟨U₀,V₀,hN,hY,_,hy'⟩ := orbit_clear o r h ht x
    have hh := congrArg (eval s) (descend_dif _ _ _ ht hy')
    simp only [eval_mul,eval_pow,eval_add,eval_C,eval_sub,hN,hY] at hh ⊢
    have hD := pow_ne_zero 3 o.reg
    field_simp
    exact mul_right_cancel₀ hD (by linear_combination hh)

end Fine

end
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

variable {c : Coef K[X]} {p : Point c} {s : K}

def Realizes (o : Orbit p s) (r : Roots c) (A B : K[X]) (l : L) : Prop :=
    Uses o r A B l ∧ l.num.natDegree ≤ 359 ∧ l.denom.natDegree ≤ 359 ∧
    ¬ IsAlgebraic K l ∧ ∃ u v : K[X], u.natDegree ≤ 359 ∧ v.natDegree ≤ 359 ∧
      u.eval s≠0 ∧ u.eval s=v.eval s ∧ l=ι₀ u/ι₀ v

theorem factor_unique [CharP K 2130706433] {w D g N Y A B A' B' : K[X]}
    (hY : Y≠0) (h : factors w D g N Y A B) (h' : factors w D g N Y A' B') :
    A=A' ∧ B=B' := by
  have h2 : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have h2' : (2:K[X]) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h2
  have hs := h.2.1.symm.trans h'.2.1
  have hd := mul_left_cancel₀ (left_ne_zero_of_mul (show (N-w)*(A-B)≠0 from h.2.2 ▸ hY))
    (h.2.2.symm.trans h'.2.2)
  exact ⟨mul_left_cancel₀ h2' (by linear_combination hs+hd),
    mul_left_cancel₀ h2' (by linear_combination hs-hd)⟩

theorem realize [Infinite K] [CharP K 2130706433] (o : Orbit p s) (r : Roots c)
    {A B : K[X]} (h : factors r.w r.D r.g p.N p.Y A B) (hY : p.Y≠0) :
    ∃ l : L, Realizes o r A B l := by
  obtain ⟨J,hj,hy⟩ := o.honest
  have he := r.on_curve (mapRingHom RatFunc.C) hj
  rw [←hy] at he
  obtain ⟨U,V,t,_,ht,hg,hN,hY'⟩ := r.monic (sub_ne_zero.mpr (o.vary r.w)) he
  have hh : Uses o r U V t := ⟨hN,hY'⟩
  obtain ⟨hn,hd,hs⟩ := orbit_specialize o r hh ht hg
  obtain ⟨hA,hB⟩ := factor_unique hY h hs
  obtain ⟨hu,hv⟩ := orbit_divides o r hh ht hg
  have hd₀ : o.D≠0 := fun hzero => o.reg (by rw [hzero,eval_zero])
  obtain ⟨hn',hd',hpol⟩ := scale_fraction hn hd
    ((natDegree_le_of_dvd hu hd₀).trans o.bound) ((natDegree_le_of_dvd hv hd₀).trans o.bound)
  let u := t.num.eval s / t.denom.eval s
  have hnu : cc u ≠ 0 := (map_ne_zero_iff _ (cc).injective).mpr (div_ne_zero hn hd)
  let l := t/cc u
  have h₁ : A.map RatFunc.C*C l=U.map RatFunc.C*C t := by
    rw [hA,Polynomial.map_mul,map_C,mul_assoc,←map_mul]
    change U.map RatFunc.C*C (cc u * (t/cc u))=_
    rw [mul_div_cancel₀ _ hnu]
  have h₂ : B.map RatFunc.C*C l⁻¹=V.map RatFunc.C*C t⁻¹ := by
    rw [hB,Polynomial.map_mul,map_C,map_inv₀,mul_assoc,←map_mul]
    have hx : (cc u)⁻¹*l⁻¹=t⁻¹ := by rw [←mul_inv,show cc u*l=t by unfold l;field_simp]
    rw [hx]
  have hu' : Uses o r A B l := by unfold Uses; rw [h₁,h₂];exact hh
  refine ⟨l,hu',hn',hd',?_,hpol⟩
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨z,hz⟩
  apply o.vary (r.D+A*C z+B*C z⁻¹)
  rw [hu'.1,hz]
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_inv₀]

end Fine

end
end
end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 530000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

def generic (ι : k →+* K) (ξ y : K) : Form k →+* L[X] :=
  curve ((cc).comp ι) (cc ξ) (cc y) 0 τ₀

theorem gen_eval (ι : k →+* K) (ξ y x : K) (F : Form k) :
    (generic ι ξ y F).eval (cc x) = ι₀ (Label.strand ι ξ y x F) := by
  rw [generic,curve_eval,add_zero]
  suffices eval₂Hom ((cc).comp ι) ![cc ξ,cc y,cc x,τ₀] =
      (ι₀).comp (Label.strand ι ξ y x) from DFunLike.congr_fun this _
  apply MvPolynomial.ringHom_ext
  · intro a; simp [Label.strand]
  intro i;fin_cases i <;> simp [Label.strand]

theorem gen_coef (ι : k →+* K) (ξ y : K) (H : Frm) :
    coef H (generic ι ξ y) = (coef H (curve ι ξ y 0 0)).map (mapRingHom RatFunc.C) := by
  have h (i j : ℕ) : generic ι ξ y (part H i j) =
      (curve ι ξ y 0 0 (part H i j)).map RatFunc.C := by
    rw [generic,curve_part _ _ _ _ _ 0]
    suffices curve ((cc).comp ι) (cc ξ) (cc y) 0 0 =
        (mapRingHom RatFunc.C).comp (curve ι ξ y 0 0) from DFunLike.congr_fun this _
    apply MvPolynomial.ringHom_ext
    · intro a; simp [curve]
    intro i; fin_cases i <;> simp [curve]
  simp only [coef,Coef.map,h,coe_mapRingHom]

theorem gen_const (ι : k →+* K) (ξ y : K) (hQ : degreeOf 2 Q=0) :
    generic ι ξ y Q=C (ι₀ (Label.strand ι ξ y 0 Q)) := by
  have hh := gen_eval ι ξ y 0 Q
  rw [←hh,generic,eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((curve_width ..).trans_eq hQ)),eval_C]

theorem single_const (ι : k →+* K) (ξ y s : K) (hQ : degreeOf 2 Q=0) :
    curve ι ξ y 0 s Q=C ((Label.strand ι ξ y 0 Q).eval s) := by
  have hh := curve_eval ι ξ y 0 s 0 Q
  rw [zero_add] at hh
  rw [Label.strand_eval,←hh,eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((curve_width ..).trans_eq hQ)),eval_C]

theorem str_at (ι : k →+* K) (ξ y s x : K) (F : Form k) :
    (curve ι ξ y 0 s F).eval x=(Label.strand ι ξ y x F).eval s := by
  rw [curve_eval,Label.strand_eval,add_zero]

theorem const_ratio {ι : k →+* K} {ξ y s α : K}
    (p : Ticket ι ξ y s α P Q H) (hQ : degreeOf 2 Q=0) :
    (Label.strand ι ξ y 0 Q).eval s=α :=
  C_injective ((single_const ι ξ y s hQ).symm.trans p.chart)

end Fine

end Aster71.Plane.QuadTaylor.Singular
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 530000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

section Package
variable {S T : Type} [CommRing S] [Field T]
def rise (e P : S) := e^2*P
def riseY (e E p q P J Q : S) :=
  e^3*(2*E*J+(e*P^2+p*P*Q+q*Q^2)*Q)

theorem packaged (φ : S →+* T) {A B P J Q e E p q : S}
    (h : φ Q ≠ 0) (hA : A=rise e P) (hB : B=riseY e E p q P J Q) :
    φ A=(φ e)^2*((φ Q)⁻¹*φ P)*φ Q ∧
    φ B=(φ e)^3*(2*φ E*((φ Q)⁻¹^3*φ J)+
      (φ e*((φ Q)⁻¹*φ P)^2+φ p*((φ Q)⁻¹*φ P)+φ q))*(φ Q)^3 := by
  simp only [hA,hB,rise,riseY,map_mul,map_add,map_pow,map_ofNat]
  constructor <;> field_simp <;> ring
end Package

variable {ι : k →+* K} {ξ y s α : K}
local notation "c₀" => (coef H (curve ι ξ y 0 0))
local notation "D₀" => (Label.strand ι ξ y 0 Q)

def goldN (ι : k →+* K) (ξ y : K) (P Q : Form k) (H : Frm) :=
  ((coef H (curve ι ξ y 0 0))).e.map RatFunc.C^2*(C (ι₀ (Label.strand ι ξ y 0 Q))⁻¹*generic ι ξ y P)

def goldY (ι : k →+* K) (ξ y : K) (P Q : Form k) (H : Frm) :=
  let c := ((coef H (curve ι ξ y 0 0))).map (mapRingHom RatFunc.C)
  let V := C (ι₀ (Label.strand ι ξ y 0 Q))⁻¹*generic ι ξ y P
  let W := C (ι₀ (Label.strand ι ξ y 0 Q))⁻¹^3*generic ι ξ y (Ray.chartJetFull P Q)
  c.e^3*(2*c.E*W+(c.e*V^2+c.p*V+c.q))

theorem Ticket.trace_at (p : Ticket ι ξ y s α P Q H) (hQ : degreeOf 2 Q=0) (x : K) :
    ∃ U V : K[X],
      ι₀ U=(goldN ι ξ y P Q H).eval (cc x)*ι₀ D₀ ∧
      ι₀ V=(goldY ι ξ y P Q H).eval (cc x)*(ι₀ D₀)^3 ∧
      U.eval s=p.point.N.eval x*(D₀).eval s ∧
      V.eval s=p.point.Y.eval x*((D₀).eval s)^3 := by
  have hs := const_ratio p hQ
  let Y₀ := Label.strand ι ξ y x P
  let J := Label.strand ι ξ y x (Ray.chartJetFull P Q)
  let U := rise (C ((c₀).e.eval x)) Y₀
  let V := riseY (C ((c₀).e.eval x)) (C ((c₀).E.eval x)) (C ((c₀).p.eval x)) (C ((c₀).q.eval x)) Y₀ J D₀
  have hn : D₀ ≠ 0 := fun h => p.nq (by rw [←hs,h,eval_zero])
  have h₀ (φ : K[X] →+* L) (nn : φ D₀ ≠0) :=
    packaged φ (A:=U) (B:=V) (P:=Y₀) (J:=J) (p:=C ((c₀).p.eval x)) (q:=C ((c₀).q.eval x))
      (e:=C ((c₀).e.eval x)) (E:=C ((c₀).E.eval x)) nn rfl rfl
  obtain ⟨hN,hY⟩ := h₀ ι₀ (RatFunc.algebraMap_ne_zero hn)
  obtain ⟨hn',hy'⟩ := packaged (evalRingHom s) (A:=U) (B:=V) (P:=Y₀) (J:=J)
    (p:=C ((c₀).p.eval x)) (q:=C ((c₀).q.eval x)) (e:=C ((c₀).e.eval x)) (E:=C ((c₀).E.eval x))
    (Q:=D₀) (by simpa only [coe_evalRingHom,hs] using p.nq) rfl rfl
  refine ⟨U,V,?_,?_,?_,?_⟩
  · simpa only [goldN,eval_mul,eval_pow,eval_C,gen_eval,eval_map_apply,RatFunc.algebraMap_C] using hN
  · simpa only [goldY,Coef.map,coe_mapRingHom,eval_mul,eval_add,eval_pow,eval_ofNat,
      eval_C,gen_eval,eval_map_apply,RatFunc.algebraMap_C] using hY
  · simpa only [Point.N,Ticket.point,eval_mul,eval_C,eval_pow,str_at,hs,coe_evalRingHom,Y₀] using hn'
  · simpa only [Point.Y,Ticket.point,eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,
      str_at,hs,coe_evalRingHom,Y₀,J] using hy'

end Fine

end Aster71.Plane.QuadTaylor.Singular
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 530000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "τ₀" => (RatFunc.X : L)

variable {ι : k →+* K} {ξ y s α : K}
local notation "c₀" => (coef H (curve ι ξ y 0 0))
local notation "D₀" => (Label.strand ι ξ y 0 Q)

theorem Ticket.vary (p : Ticket ι ξ y s α P Q H) (hQ : degreeOf 2 Q=0)
    (x : K) (a b : k) (he : eval₂Hom ι ![ξ,y,x,s] (part H 2 1) ≠ 0)
    (hvar : eval₂Hom ι ![ξ,y,x,s] (wedge P Q a b)≠0) :
    ∀ A : K[X], goldN ι ξ y P Q H ≠ A.map RatFunc.C := by
  intro A hA
  have hd : D₀≠0 := fun h => p.nq (by rw [←const_ratio p hQ,h,eval_zero])
  have hn := RatFunc.algebraMap_ne_zero hd
  have hx := congrArg (eval (cc x)) hA
  simp only [goldN,eval_mul,eval_pow,eval_C,eval_map_apply,gen_eval] at hx
  have h₀ : C ((c₀).e.eval x)^2*Label.strand ι ξ y x P=C (A.eval x)*D₀ := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul,map_pow,RatFunc.algebraMap_C]
    rw [←hx,mul_assoc,mul_right_comm ((ι₀ D₀)⁻¹),inv_mul_cancel₀ hn,one_mul]
  have hx₀ : (c₀).e.eval x ≠ 0 := by
    change (curve ι ξ y 0 0 (part H 2 1)).eval x ≠ 0
    rw [curve_part ι ξ y 0 0 s,curve_eval,add_zero];exact he
  have hline (v : K) : (c₀).e.eval x ^ 2 * eval₂Hom ι ![ξ,y,x,v] P =
      A.eval x * eval₂Hom ι ![ξ,y,x,v] Q := by
    have hv := congrArg (eval v) h₀
    rw [eval_mul,eval_pow,eval_C,eval_mul,eval_C,Label.strand_eval] at hv
    have heq := curve_eval ι ξ y 0 v x Q
    rw [single_const ι ξ y v hQ,eval_C,add_zero] at heq
    rwa [heq] at hv
  apply hvar
  simp only [wedge,map_sub,map_mul,Label.eval_fixed]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx₀)
  rw [mul_zero]
  linear_combination (eval₂Hom ι ![ξ,y,x,ι b] Q)*hline (ι a) -
    (eval₂Hom ι ![ξ,y,x,ι a] Q)*hline (ι b)

def Ticket.orbit (p : Ticket ι ξ y s α P Q H) (hQ : degreeOf 2 Q=0)
    (hz : degreeOf 3 Q ≤ 359) (x : K) (a b : k)
    (he : eval₂Hom ι ![ξ,y,x,s] (part H 2 1) ≠ 0)
    (hvar : eval₂Hom ι ![ξ,y,x,s] (wedge P Q a b)≠0) :
    Orbit p.point s where
  D := D₀
  N := goldN ι ξ y P Q H
  Y := goldY ι ξ y P Q H
  reg := by rw [const_ratio p hQ];exact p.nq
  bound := (Label.strand_width ..).trans hz
  vary := p.vary hQ x a b he hvar
  contact := p.trace_at hQ
  honest := by
    let ψ := generic ι ξ y
    let d := coef H ψ
    let β := C ((ι₀ D₀)⁻¹)
    let V := β*ψ P
    let W := β^3*ψ (Ray.chartJetFull P Q)
    have hd : D₀≠0 := fun h => p.nq (by rw [←const_ratio p hQ,h,eval_zero])
    have hm : ψ Q*β=1 := by
      unfold ψ β
      rw [gen_const ι ξ y hQ,←map_mul,mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hd),map_one]
    have hh : d.R V W = 0 := divide_through d hm rfl ⟨_,rfl,(p.flow.scaled p.weight ψ).1⟩
    have h₁ : (c₀).map (mapRingHom RatFunc.C)=d := (gen_coef ι ξ y H).symm
    have hN : goldN ι ξ y P Q H=d.e^2*V := by rw [←h₁];rfl
    have hY : goldY ι ξ y P Q H=d.e^3*(2*d.E*W+(d.e*V^2+d.p*V+d.q)) := by rw [←h₁];rfl
    rw [←normalize_map,h₁,hN,hY]
    exact ⟨d.e^3*d.E*W,transformed d V W hh,(value d V W).symm⟩

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
