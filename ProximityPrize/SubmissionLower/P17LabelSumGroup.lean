import ProximityPrize.SubmissionLower.P17Vale6x11Group

section PartP16LabelSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def massN (a w : ℕ) := ((amt (debitI a w 0 0)).toNat/864)
def sumN (a w b u n : ℕ) := (amt (tailI (a+b) (w+u) b u n)).toNat/864

theorem div864 (n : ℕ) : ((864*(n:ℤ)).toNat/864)=n := by omega

theorem massN_eq (a w : ℕ) : massN a w = mass a w := by
  rw [massN,debitI_eq,mass_eq,Layers.debit]
  simp only [Nat.zero_le, and_self, if_true, Nat.sub_zero, div864]

theorem sumN_eq (hb : 0<b) (hu : 0<u)
    (ha : ∀ i<n,i*b≤a) (hw : ∀ i<n,i*u≤w) :
    sumN a w b u n=∑ i∈range n,mass (a-i*b) (w-i*u) := by
  have he (i) (hi : i∈range n) : (debit (a+b) (w+u) ((i+1)*b) ((i+1)*u):ℤ)=
      (mass (a-i*b) (w-i*u):ℤ) := by
    have h₁ := ha i (mem_range.mp hi)
    have h₂ := hw i (mem_range.mp hi)
    rw [mass_eq,Layers.debit,Nat.succ_mul,Nat.succ_mul,if_pos (by omega),
      Nat.add_sub_add_right,Nat.add_sub_add_right]
  rw [sumN,tailI_eq hb hu,sum_congr rfl he,←Nat.cast_sum]
  exact div864 _

theorem shiftedN_eq (hb : 0<b) (hu : 0<u) (ha : n*b≤a) (hw : n*u≤w)
    (hj : j≤b) (hk : h≤u) :
    (sumN (a-j) (w-h) b u n:ℤ)=∑ i∈range n,(mass (a-i*b-j) (w-i*u-h):ℤ) := by
  have h₁ (i) (hi : i<n) : i*b≤a-j := by
    have ht := (Nat.mul_le_mul_right b hi).trans ha
    rw [Nat.succ_mul] at ht
    omega
  have h₂ (i) (hi : i<n) : i*u≤w-h := by
    have ht := (Nat.mul_le_mul_right u hi).trans hw
    rw [Nat.succ_mul] at ht
    omega
  rw [sumN_eq hb hu h₁ h₂,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.sub_right_comm a,Nat.sub_right_comm w]

theorem totalN_eq (hb : 0<b) (hu : 0<u) (ha : n*b≤a) (hw : n*u≤w) :
    (sumN a w b u n:ℤ)=∑ i∈range n,(mass (a-i*b) (w-i*u):ℤ) := by
  simpa only [Nat.sub_zero] using shiftedN_eq hb hu ha hw (Nat.zero_le b) (Nat.zero_le u)

theorem finalN_eq (hb : 0<b) (hu : 0<u) (ha : n*b≤a) (hw : n*u≤w) :
    (sumN (a-b) (w-u) b u n:ℤ)=∑ i∈range n,(mass (a-(i+1)*b) (w-(i+1)*u):ℤ) := by
  simpa only [Nat.sub_sub,Nat.succ_mul] using shiftedN_eq hb hu ha hw (le_refl b) (le_refl u)

end Pine71.Port
end
end PartP16LabelSum

section PartP16LabelWeight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def orderAt (a w k : ℕ) := sumN (a-1) (w-k) 1 k (w/k)
def momentAt (a w : ℕ) := 2*orderAt a w 2+3*orderAt a w 3

theorem layer_mass {k : ℕ} {v : Coord} (ha : j≤a) (hw : j*k≤w)
    (hd : ∀x:Shape,ord (x+Finsupp.single v j) = ord x+j*k) :
    (Finset.filter (fun x => j≤x v) (Contact.entries a w w)).card = mass (a-j) (w-j*k) := by
  let V : Shape := Finsupp.single v j
  have he (x : Shape) : (x+V).degree=x.degree+j := by simp [V,Finsupp.degree_single]
  symm
  unfold mass
  refine card_bij (fun x _ => x+V) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
  · intro x hx
    obtain ⟨hl,hu,_⟩ := entry.mp hx
    have H : ord (x+V)≤w := (hd x).le.trans (by omega)
    rw [mem_filter,entry,he]
    exact ⟨⟨by omega,H,by rw [ord_eq] at H;omega⟩,by simp [V]⟩
  intro x hx
  obtain ⟨hx,hj⟩ := mem_filter.mp hx
  have hv : V≤x := by
    intro i
    by_cases h : i=v
    · subst i; simpa [V] using hj
    · simp [V,Ne.symm h]
  have hr := tsub_add_cancel_of_le hv
  obtain ⟨hl,hu,_⟩ := entry.mp hx
  refine ⟨x-V,entry.mpr ?_,hr⟩
  have h₀ := he (x-V)
  have h₁ : ord (x-V+V)=ord (x-V)+j*k := hd _
  rw [hr] at h₀ h₁
  exact ⟨by omega,by omega,by rw [ord_eq (x-V)] at h₁;omega⟩

theorem orderAt_eq {k : ℕ} {v : Coord} (ha : w≤a) (hk : 0<k)
    (hd : ∀(x:Shape) j,ord (x+Finsupp.single v j) = ord x+j*k)
    (hx : ∀x:Shape,x v*k≤ord x) :
    orderAt a w k = ∑ x ∈ Contact.entries a w w,x v := by
  have hw : w/k*k≤w := Nat.div_mul_le_self .. 
  have hu : w/k*1≤a := by rw [mul_one];exact (Nat.div_le_self ..).trans ha
  have h₀ := shiftedN_eq (by decide : 0<1) hk hu hw (le_refl 1) (le_refl k)
  apply Nat.cast_injective (R:=ℤ)
  rw [orderAt,h₀,←Nat.cast_sum]
  congr 1
  have he (i) (hi : i∈range (w/k)) : mass (a-i*1-1) (w-i*k-k) =
      (∑ x ∈ Contact.entries a w w,if i+1≤x v then (1:ℕ) else 0) := by
    have hn : i+1≤w/k := mem_range.mp hi
    have h₁ := (Nat.mul_le_mul_right k hn).trans hw
    have h₂ := hn.trans ((Nat.div_le_self ..).trans ha)
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,mul_one,Nat.sub_sub,Nat.sub_sub,←Nat.succ_mul,
      layer_mass h₂ h₁ (fun x => hd x _)]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro x hx'
  have H := (Nat.le_div_iff_mul_le hk).mpr ((hx x).trans (entry.mp hx').2.1)
  have h : (range (w/k)).filter (fun i => i+1≤x v) = range (x v) := by
    ext i
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]

theorem momentAt_eq (ha : w≤a) : momentAt a w = moment a w := by
  rw [momentAt,orderAt_eq (v:=2) ha (by decide),orderAt_eq (v:=3) ha (by decide),
    moment,mul_sum,mul_sum,←sum_add_distrib]
  · exact sum_congr rfl fun x _ => (Banner.tail_eq x).symm
  all_goals
    intros
    simp [ord_eq,Finsupp.single_apply]
    <;> omega

end Pine71.Port
end
end PartP16LabelWeight

section PartP16LabelCurve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

def shell (a w : ℤ) (r : ℕ) :=
  a*(24*w^3+252*w^2+792*w+gradeA r) + w*gradeB r+gradeC r -
    (11*w^4+94*w^3+132*w^2)

theorem shell_eq (h : w≤a) : shell a w (w%6)=864*(mass a w:ℤ) := by
  have he := debitI_eq a w 0 0
  simp only [debitI,Layers.debit,Nat.zero_le,and_self,if_true,Nat.sub_zero] at he
  rw [mass_eq,←he,rubric,amt_plus,amt_plus,amt_plus,amt_flip,amt_source]
  unfold adjust
  rw [if_neg (show ¬ a+1≤w by omega),if_neg (show ¬ 2*(a+1)≤w by omega),
    if_neg (show ¬ 3*(a+1)≤w by omega)]
  simp [shell,amt]

theorem order_eq (h : w≤a) (ht : 0<t) :
    orderAt a w t=∑ i∈range (w/t),mass (a-(i+1)) (w-(i+1)*t) := by
  have h₀ (i : ℕ) (hi : i<w/t) : (i+1)*t ≤ w := (Nat.le_div_iff_mul_le ht).mp hi
  have h₁ (i : ℕ) (hi : i<w/t) : i+1 ≤ a :=
    le_trans (Nat.le_mul_of_pos_right _ ht) ((h₀ i hi).trans h)
  rw [orderAt,sumN_eq (by decide : 0<1) ht (fun i hi => by rw [mul_one];have := h₁ i hi; omega)
    (fun i hi => by have hx := h₀ i hi;rw [Nat.succ_mul] at hx;omega)]
  simp only [Nat.succ_mul,Nat.sub_sub,mul_one,Nat.add_comm]

theorem order_step (h : w≤a) (ht : 0<t) :
    orderAt (a+1) (w+t) t=mass a w+orderAt a w t := by
  have h' (i : ℕ) (hi : i<(w+t)/t) : (i+1)*t ≤ w+t := (Nat.le_div_iff_mul_le ht).mp hi
  have h₁ : ∀ i<(w+t)/t,i*1 ≤ a := by
    intro i hi
    have hz : i+1 ≤ w/t+1 := by rw [←Nat.add_div_right _ ht];exact hi
    have := (Nat.div_le_self w t).trans h
    omega
  unfold orderAt
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,sumN_eq (by decide : 0<1) ht h₁
    (fun i hi => by have he := h' i hi;rw [Nat.succ_mul] at he;omega)]
  rw [Nat.add_div_right _ ht,sum_range_succ',←orderAt,order_eq h ht]
  simp only [zero_mul,Nat.sub_zero,mul_one,add_comm]

def axis2 (a w : ℤ) : ℕ → ℤ
  | 0 => a*(90*w^4+900*w^3+2520*w^2+2160*w+0)+(-42*w^5-345*w^4-400*w^3+1260*w^2+1872*w+0)
  | 1 => a*(90*w^4+900*w^3+2520*w^2+540*w-4050)+(-42*w^5-345*w^4-400*w^3+2070*w^2+2682*w-3965)
  | 2 => a*(90*w^4+900*w^3+2520*w^2+2160*w+2880)+(-42*w^5-345*w^4-400*w^3+1260*w^2+912*w+3200)
  | 3 => a*(90*w^4+900*w^3+2520*w^2+540*w-4050)+(-42*w^5-345*w^4-400*w^3+2070*w^2+2682*w-3645)
  | 4 => a*(90*w^4+900*w^3+2520*w^2+2160*w+0)+(-42*w^5-345*w^4-400*w^3+1260*w^2+1872*w-320)
  | _ => a*(90*w^4+900*w^3+2520*w^2+540*w-1170)+(-42*w^5-345*w^4-400*w^3+2070*w^2+1722*w-445)

theorem axis2_step (a w : ℤ) (r : ℕ) (hr : r<6) :
    axis2 (a+1) (w+2) ((r+2)%6) = 30*shell a w r+axis2 a w r := by
  interval_cases r <;> norm_num [shell,axis2,gradeA,gradeB,gradeC] <;> ring

theorem axis2_eq (h : w≤a) :
    axis2 a w (w%6)=25920*(orderAt a w 2:ℤ) := by
  induction w using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    by_cases hw : w<2
    · rw [order_eq h (by decide),Nat.div_eq_of_lt hw,sum_range_zero]
      interval_cases w <;> norm_num [axis2] <;> ring
    obtain ⟨t,rfl⟩ : ∃ t,w=t+2 := ⟨w-2,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j,a=j+1 := ⟨a-1,by omega⟩
    have hj : t≤j := by omega
    rw [order_step hj (by decide),Nat.add_mod t 2 6]
    push_cast
    rw [axis2_step _ _ _ (by omega),shell_eq hj,ih t (by omega) hj]
    ring


def axis3 (a w : ℤ) : ℕ → ℤ
  | 0 => a*(60*w^4+480*w^3+720*w^2+0*w+0)+(-26*w^5-140*w^4+260*w^3+1080*w^2+576*w+0)
  | 1 => a*(60*w^4+480*w^3+720*w^2-960*w-300)+(-26*w^5-140*w^4+260*w^3+1400*w^2-874*w-620)
  | 2 => a*(60*w^4+480*w^3+720*w^2-1920*w-3840)+(-26*w^5-140*w^4+260*w^3+1720*w^2-704*w-4480)
  | 3 => a*(60*w^4+480*w^3+720*w^2+0*w+1620)+(-26*w^5-140*w^4+260*w^3+1080*w^2-234*w+1620)
  | 4 => a*(60*w^4+480*w^3+720*w^2-960*w-1920)+(-26*w^5-140*w^4+260*w^3+1400*w^2-64*w-2240)
  | _ => a*(60*w^4+480*w^3+720*w^2-1920*w-2220)+(-26*w^5-140*w^4+260*w^3+1720*w^2-1514*w-2860)

theorem axis3_step (a w : ℤ) (r : ℕ) (hr : r<6) :
    axis3 (a+1) (w+3) ((r+3)%6) = 30*shell a w r+axis3 a w r := by
  interval_cases r <;> norm_num [shell,axis3,gradeA,gradeB,gradeC] <;> ring

theorem axis3_eq (h : w≤a) :
    axis3 a w (w%6)=25920*(orderAt a w 3:ℤ) := by
  induction w using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    by_cases hw : w<3
    · rw [order_eq h (by decide),Nat.div_eq_of_lt hw,sum_range_zero]
      interval_cases w <;> norm_num [axis3] <;> ring
    obtain ⟨t,rfl⟩ : ∃ t,w=t+3 := ⟨w-3,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j,a=j+1 := ⟨a-1,by omega⟩
    have hj : t≤j := by omega
    rw [order_step hj (by decide),Nat.add_mod t 3 6]
    push_cast
    rw [axis3_step _ _ _ (by omega),shell_eq hj,ih t (by omega) hj]
    ring


end Flex

end Pine71.Port
end
end PartP16LabelCurve

section PartP16LabelDrop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

def flux (a w : ℤ) := a*(360*w^4+3240*w^3+7200*w^2)-(162*w^5+1110*w^4+20*w^3)

theorem flux_error (a w : ℤ) (ha : 0≤a) (ha' : a≤147500) (hw : 0≤w) (hw' : w≤63000)
    (r : ℕ) (hr : r<6) :
    let M := 2*axis2 a w r+3*axis3 a w r
    M-100000000000000 ≤ flux a w ∧ flux a w ≤ M+100000000000000 := by
  have hw₂ : w^2≤63000^2 := by gcongr
  have hw₁ : 0≤w^2 := sq_nonneg _
  have hx : 0≤a*w := mul_nonneg ha hw
  have hx' : a*w≤147500*63000 := by gcongr
  interval_cases r <;> simp only [axis2,axis3,flux] <;> constructor <;> linarith

theorem flux_approx (hw : w≤a) (hw' : w≤63000) (ha : a≤147500) :
    25920*(moment a w:ℤ)-100000000000000 ≤ flux a w ∧
    flux a w ≤ 25920*(moment a w:ℤ)+100000000000000 := by
  have hx := flux_error a w (by omega) (by omega) (by omega) (by omega) (w%6) (by omega)
  rw [←momentAt_eq hw,momentAt]
  dsimp only at hx
  rw [axis2_eq hw,axis3_eq hw] at hx
  push_cast
  omega

def drop (a w b u : ℤ) := flux a w - flux (a-b) (w-u)

set_option maxHeartbeats 9600000 in
theorem drop_step (a w b u r t : ℤ) :
    drop (a-5*r) (w-5*t) b u + 10*drop (a-3*r) (w-3*t) b u +
      5*drop (a-r) (w-t) b u =
    drop a w b u + 5*drop (a-4*r) (w-4*t) b u + 10*drop (a-2*r) (w-2*t) b u := by
  unfold drop flux
  ring

theorem drop_sum (a w b u r t : ℤ) (n : ℕ) :
    mid n (fun i => drop (a-i*r) (w-i*t) b u) =
    ∑ i∈range n,drop (a-i*r) (w-i*t) b u := by
  apply mid_eq
  intro i _
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_mul,one_mul,←sub_sub]
  exact drop_step _ _ _ _ _ _

end Flex

end Pine71.Port
end
end PartP16LabelDrop
