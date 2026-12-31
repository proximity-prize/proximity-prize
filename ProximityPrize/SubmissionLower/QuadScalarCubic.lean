import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option linter.all false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular

open Polynomial

variable {K : Type} [Field K]

private def Top (P : K[X]) (n : ℕ) (a : K) : Prop :=
  P.natDegree ≤ n ∧ P.coeff n = a

namespace Top

variable {P Q : K[X]} {i j : ℕ} {a b : K}

theorem add (hP : Top P i a) (hQ : Top Q i b) : Top (P+Q) i (a+b) :=
  ⟨(natDegree_add_le ..).trans (max_le hP.1 hQ.1), by rw [coeff_add,hP.2,hQ.2]⟩

theorem mul (hP : Top P i a) (hQ : Top Q j b) : Top (P*Q) (i+j) (a*b) :=
  ⟨(natDegree_mul_le ..).trans (Nat.add_le_add hP.1 hQ.1),
    by rw [coeff_mul_add_eq_of_natDegree_le hP.1 hQ.1,hP.2,hQ.2]⟩

theorem other (h : P.natDegree < i) : Top P i (0 : K) :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

theorem typed (P : K[X]) : Top P P.natDegree P.leadingCoeff :=
  ⟨le_rfl,coeff_natDegree⟩

theorem shift (h : Top P (i+1) a) : Top P.derivative i (a*((i:K)+1)) :=
  ⟨(natDegree_derivative_le P).trans (by have := h.1; omega),
    by rw [coeff_derivative,h.2]⟩

theorem constant (a : K) : Top (C a) 0 a :=
  ⟨by simp,by simp⟩

theorem vanish (h : Top P i a) (he : P = 0) : a = 0 := by
  rw [←h.2,he,coeff_zero]

theorem finish (h : Top P i a) (ha : a ≠ 0) : P.natDegree = i :=
  le_antisymm h.1 (le_natDegree_of_ne_zero (h.2.symm ▸ ha))

end Top

def scalarAcceleration (V T : K[X]) : K[X] :=
  V*V.derivative+T

private theorem top_second {V T : K[X]} {d : ℕ} {a : K} (h : Top V d a) (hd : 3 ≤ d)
    (ht : T.natDegree ≤ d+1) :
    Top (scalarAcceleration V T) (2*d-1) ((d:K)*a^2) := by
  have hV : Top V ((d-1)+1) a := by simpa [show d-1+1=d by omega] using h
  have hx := h.mul hV.shift
  have hd' : d+(d-1) = 2*d-1 := by omega
  rw [hd'] at hx
  have hcast : ((d-1:ℕ):K)+1=(d:K) := by
    rw [←Nat.cast_succ]
    congr 1
    omega
  rw [hcast] at hx
  have he := hx.add (Top.other (show T.natDegree<2*d-1 by omega))
  rw [add_zero,show a*(a*(d:K))=(d:K)*a^2 by ring] at he
  exact he

def scalarQuadLaw (E A B C₃ C₀ D F V W : K[X]) : K[X] :=
  E*W^2+(A*V+B)*W+C₃*V^3+C₀*V^2+D*V+F

/-- In the nonvertical case without a square-slope differentiated term,
a slope polynomial of degree at least three has degree exactly three and
the leading coefficient of the differentiated square is constant. -/
theorem scalar_cubic_degree [CharP K 2130706433]
    {E A B C₃ C₀ D F V T : K[X]} (hE : E ≠ 0)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 4) (hG : C₃.natDegree ≤ 1)
    (hC : C₀.natDegree ≤ 3)
    (hD : D.natDegree ≤ 5) (hF : F.natDegree ≤ 7)
    (hV : 3 ≤ V.natDegree) (hsmall : V.natDegree < 2130706433)
    (hT : T.natDegree ≤ V.natDegree+1)
    (hEq : scalarQuadLaw E A B C₃ C₀ D F V (scalarAcceleration V T) = 0) :
    V.natDegree = 3 ∧ E.natDegree = 0 := by
  let d := V.natDegree
  let a := V.leadingCoeff
  let W := scalarAcceleration V T
  have hW := top_second (Top.typed V) hV hT
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hV)
  have hd : (d:K) ≠ 0 := fun h => (Nat.not_le.mpr hsmall)
    (Nat.le_of_dvd (show 0<d by omega) ((CharP.cast_eq_zero_iff K 2130706433 d).mp h))
  have hww := hW.mul hW
  have hp : Top (E*W^2) (E.natDegree+(2*d-1+(2*d-1)))
      (E.leadingCoeff*((d:K)*a^2*((d:K)*a^2))) := by
    simpa only [pow_two] using (Top.typed E).mul hww
  let Rest := (A*V+B)*W+C₃*V^3+C₀*V^2+D*V+F
  have hrest : Rest.natDegree ≤ 3*d+1 := by
    have h0 : (A*V+B).natDegree ≤ d+2 :=
      (natDegree_add_le ..).trans (max_le
        ((natDegree_mul_le ..).trans (by omega)) (by omega))
    have hWbound : W.natDegree ≤ 2*d-1 := hW.1
    have h1 : ((A*V+B)*W).natDegree ≤ 3*d+1 :=
      (natDegree_mul_le ..).trans (by omega)
    have hg : (C₃*V^3).natDegree ≤ 3*d+1 :=
      (natDegree_mul_le ..).trans (by rw [natDegree_pow]; omega)
    have h2 : (C₀*V^2).natDegree ≤ 3*d+1 :=
      (natDegree_mul_le ..).trans (by rw [natDegree_pow]; omega)
    have h3 : (D*V).natDegree ≤ 3*d+1 :=
      (natDegree_mul_le ..).trans (by omega)
    exact (natDegree_add_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le h1 hg)) h2)) h3))
      (by omega))
  have hcmp : E.natDegree+(2*d-1+(2*d-1)) ≤ 3*d+1 := by
    by_contra! hbad
    have hz := (hp.add (Top.other (hrest.trans_lt hbad))).vanish
      (show E*W^2+Rest=0 by unfold Rest; simpa only [scalarQuadLaw,add_assoc] using hEq)
    rw [add_zero] at hz
    have he' : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hE
    exact mul_ne_zero he' (mul_ne_zero (mul_ne_zero hd (pow_ne_zero 2 ha))
      (mul_ne_zero hd (pow_ne_zero 2 ha))) hz
  omega

private theorem cubic_head {e : K} {A B C₃ C₀ D F V T : K[X]} (he : e ≠ 0)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 4) (hG : C₃.natDegree = 0)
    (hC : C₀.natDegree ≤ 3)
    (hD : D.natDegree ≤ 5) (hF : F.natDegree ≤ 7)
    (hV : V.natDegree = 3) (hT : T.natDegree ≤ 4)
    (hEq : scalarQuadLaw (C e) A B C₃ C₀ D F V (scalarAcceleration V T) = 0) [CharP K 2130706433] :
    A.coeff 2 = -3*e*V.coeff 3 := by
  let a := V.coeff 3
  let W := scalarAcceleration V T
  have v : Top V 3 a := ⟨hV.le,rfl⟩
  have w : Top W 5 (3*a^2) := top_second v (by decide) hT
  have hh : Top A 2 (A.coeff 2) := ⟨hA,rfl⟩
  have hWV : Top ((A*V+B)*W) 10 (A.coeff 2*a*(3*a^2)) := by
    simpa only [add_zero] using ((hh.mul v).add (Top.other (hB.trans_lt (by decide)))).mul w
  have hWW : Top (C e*W^2) 10 (e*(3*a^2*(3*a^2))) := by
    simpa only [pow_two] using (Top.constant e).mul (w.mul w)
  have hg : Top (C₃*V^3) 10 (0 : K) := Top.other <|
    (natDegree_mul_le ..).trans_lt (by rw [natDegree_pow,hV]; omega)
  have hc : Top (C₀*V^2) 10 (0 : K) := Top.other <|
    (natDegree_mul_le ..).trans_lt (by rw [natDegree_pow,hV]; omega)
  have hd : Top (D*V) 10 (0 : K) := Top.other <|
    (natDegree_mul_le ..).trans_lt (by omega)
  have hf : Top F 10 (0 : K) := Top.other (hF.trans_lt (by decide))
  have hz := (((((hWW.add hWV).add hg).add hc).add hd).add hf).vanish hEq
  have ha : a ≠ 0 := by
    dsimp only [a]
    rw [←hV,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hV)
  have hthree : (3:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 3).mp (by decide))
  have heq : (A.coeff 2+3*e*a)*(3*a^3)=0 := by
    linear_combination hz
  have hneg := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_right
    (mul_ne_zero hthree (pow_ne_zero _ ha)))
  simpa [a,neg_mul] using hneg

/-- Two cubic slopes satisfying the same quadratic law have equal
positive-degree coefficients. The auxiliary derivatives must respect the
degree of the difference before specialization. -/
theorem scalar_cubic_difference [CharP K 2130706433]
    {e : K} {A B C₃ C₀ D F V V' T T' : K[X]} (he : e ≠ 0)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 4) (hG : C₃.natDegree = 0)
    (hC : C₀.natDegree ≤ 3)
    (hD : D.natDegree ≤ 5) (hF : F.natDegree ≤ 7)
    (hV : V.natDegree = 3) (hV' : V'.natDegree = 3)
    (hT : T.natDegree ≤ 4) (hT' : T'.natDegree ≤ 4)
    (hstep : (T-T').natDegree ≤ (V-V').natDegree+1)
    (hEq : scalarQuadLaw (C e) A B C₃ C₀ D F V (scalarAcceleration V T) = 0)
    (hEq' : scalarQuadLaw (C e) A B C₃ C₀ D F V' (scalarAcceleration V' T') = 0) :
    (V-V').natDegree = 0 := by
  let a := V.coeff 3
  let W := scalarAcceleration V T
  let W' := scalarAcceleration V' T'
  let Δ := V-V'
  let j := Δ.natDegree
  let c := Δ.coeff j
  have hthree : (3:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 3).mp (by decide))
  have head := cubic_head he hA hB hG hC hD hF hV hT hEq
  have head' := cubic_head he hA hB hG hC hD hF hV' hT' hEq'
  have ha' : V'.coeff 3 = a := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hthree) he)
    exact head'.symm.trans head
  by_contra hj
  change j ≠ 0 at hj
  have hj_pos := Nat.pos_of_ne_zero hj
  have hle : j ≤ 3 :=
    (natDegree_sub_le V V').trans (max_le hV.le hV'.le)
  have hj3 : j < 3 := by
    by_contra! h
    have hh : j=3 := by omega
    have hΔ : Δ ≠ 0 := fun h => hj (show Δ.natDegree = 0 by simp [h])
    have hc : c ≠ 0 := by
      dsimp only [c,j]
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hΔ
    apply hc
    change Δ.coeff j = 0
    rw [hh,show Δ = V-V' from rfl,coeff_sub,ha',sub_self]
  have ha : a ≠ 0 := by
    dsimp only [a]
    rw [←hV,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hV)
  have hc : c ≠ 0 := by
    dsimp only [j,c]
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => hj (show Δ.natDegree = 0 by simp [h]))
  have v : Top V 3 a := ⟨hV.le,rfl⟩
  have v' : Top V' 3 a := ⟨hV'.le,ha'⟩
  have w : Top W 5 (3*a^2) := top_second v (by decide) hT
  have w' : Top W' 5 (3*a^2) := top_second v' (by decide) hT'
  have hd : Top Δ j c := ⟨le_rfl,rfl⟩
  have hΔ' : Top Δ ((j-1)+1) c := by
    rw [show (j-1)+1=j by omega]
    exact hd
  have hcast : ((j-1:ℕ):K)+1=(j:K) := by
    rw [←Nat.cast_succ]
    congr 1
    omega
  have h1 := v.mul hΔ'.shift
  rw [show 3+(j-1)=j+2 by omega,hcast] at h1
  have h2 := hd.mul (v'.shift (i:=2))
  rw [show ((2:ℕ):K)+1=3 by norm_num] at h2
  have ht : Top (T-T') (j+2) (0 : K) :=
    Top.other (hstep.trans_lt (Nat.lt_succ_self _))
  have hu : Top (W-W') (j+2) (a*((j:K)+3)*c) := by
    have hz := (h1.add h2).add ht
    change Top _ _ (a*(c*(j:K))+c*(a*3)+0) at hz
    rw [show a*(c*(j:K))+c*(a*3)+0 = a*((j:K)+3)*c by ring] at hz
    rw [show W-W'=V*Δ.derivative+Δ*V'.derivative+(T-T') by
      simp only [W,W',scalarAcceleration,Δ,map_sub]
      ring]
    exact hz
  let M := C e*(W+W')+A*V+B
  let N := A*W'+C₃*(V^2+V*V'+V'^2)+C₀*(V+V')+D
  have hA₂ : Top A 2 (-3*e*a) := ⟨hA,head⟩
  have hM : Top M 5 (3*e*a^2) := by
    have h := (((Top.constant e).mul (w.add w')).add (hA₂.mul v)).add
      (Top.other (hB.trans_lt (by decide : 4<5)))
    convert h using 1 <;> ring
  have hN : Top N 7 (-9*e*a^3) := by
    have hz : Top (C₀*(V+V')) 7 (0:K) := Top.other <|
      (natDegree_mul_le ..).trans_lt (by have := (v.add v').1; omega)
    have hs : (V^2+V*V'+V'^2).natDegree ≤ 6 := by
      refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_pow,hV]
      · exact (natDegree_mul_le ..).trans (by omega)
      · rw [natDegree_pow,hV']
    have hg : Top (C₃*(V^2+V*V'+V'^2)) 7 (0:K) := Top.other <|
      (natDegree_mul_le ..).trans_lt (by omega)
    have h := (((hA₂.mul w').add hg).add hz).add (Top.other (hD.trans_lt (by decide : 5<7)))
    convert h using 1 <;> ring
  have hz : (W-W')*M+Δ*N=0 := by
    dsimp only [M,N,W,W',Δ,scalarQuadLaw] at *
    linear_combination hEq-hEq'
  have hk := hu.mul hM
  rw [show j+2+5=j+7 by omega] at hk
  have hv := (hk.add (hd.mul hN)).vanish hz
  have hj0 : (j:K) ≠ 0 := fun h => (Nat.not_le.mpr (show j<2130706433 by omega))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) ((CharP.cast_eq_zero_iff K 2130706433 j).mp h))
  have hc0 : 3*e*a^3*(j:K)*c = 0 := by linear_combination hv
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hthree he) (pow_ne_zero _ ha)) hj0) hc) hc0

end Aster71.Plane.QuadTaylor.Singular
