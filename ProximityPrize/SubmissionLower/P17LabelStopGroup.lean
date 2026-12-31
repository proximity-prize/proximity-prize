import ProximityPrize.SubmissionLower.P17Vale6x11Group
import ProximityPrize.SubmissionLower.P17LabelSumGroup
import ProximityPrize.SubmissionLower.P16LabelRapid
import ProximityPrize.SubmissionLower.P16LabelKernel

section PartP16LabelStop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 320000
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

def rudimentary (l a w : ℕ) := (1069*l+47234*a)*((l+1)*mass a w)

theorem empty (hu : course ξ J T a w l r U)
    (ht : T.Nonempty) (hr : 1069*l+47234*a≤r) : U=⊥ := by
  obtain ⟨z,hz⟩ := ht
  apply eq_bot_iff.mpr
  intro F hF
  apply (Submodule.mem_bot _).mpr
  by_contra hn
  obtain ⟨hd,hb⟩ := mem_palette.mp (hu.1 hF)
  have he := hu.2 F hF z hz F.natDegree a (by omega)
  rw [Polynomial.coeff_taylor_natDegree] at he
  obtain ⟨n,hx⟩ := Exact.of_ne (J z) (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hm := (hx.order.mp he).trans hx.upper
  exact Nat.not_succ_le_self _ (hm.trans (flat_mem.mp (hb _)).1)

theorem finish_any (ξ : K→+*E) (J : K→Coord→E) (ht : T.Nonempty) (l a w : ℕ) :
    MaxCost ξ J T a w l (rudimentary l a w) := by
  intro n V h
  let k := 1069*l+47234*a
  let s := min n k
  let f := fun r => finrank E (V r)
  have h₀ : (∑ r∈range s,f r) ≤ rudimentary l a w := by
    refine le_trans (b:=∑ _∈range s,(l+1)*mass a w) ?_ ?_
    · refine sum_le_sum fun r hr => ?_
      rw [mass_eq]
      exact (Submodule.finrank_mono (h _ ((mem_range.mp hr).trans_le (min_le_left ..))).1).trans_eq
        ((palette_dim ..).trans (congrArg ((l+1)*·) (flat.frame_rank _ _ _)))
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (min_le_right ..)
  have h₁ : (∑ r∈range (n-s),f (s+r))=0 := by
    apply sum_eq_zero
    intro r hr
    rw [mem_range] at hr
    dsimp only [s,k] at *
    unfold f
    rw [empty (h _ (by omega)) ht (by omega),finrank_bot]
  have he := sum_range_add f s (n-s)
  rw [Nat.add_sub_of_le (min_le_left n k),h₁,add_zero] at he
  exact he.le.trans h₀

theorem MaxCost.larger (h : MaxCost ξ J T a w l c) (hle : c≤d) :
    MaxCost ξ J T a w l d := fun n V hV => (h n V hV).trans hle

theorem MaxCost.restrict (h : MaxCost ξ J T a w l c) (hs : T⊆T₁) :
    MaxCost ξ J T₁ a w l c :=
  fun n V hV => h n V (fun r hr => ⟨(hV r hr).1,
    fun p hp z hz => (hV r hr).2 p hp z (hs hz)⟩)

end Pine71.Port
end
end PartP16LabelStop

section PartP16LabelSteps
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
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

def Settled (ξ : K→+*E) (J : K→Coord→E) (T : Finset K)
    (a w l α : ℕ) (χ : ℤ) :=
  ∃ c,MaxCost ξ J T a w l c ∧ (c:ℤ) ≤ χ+α*moment a w

theorem Owes.step (h : Owes ξ J T L b u a w l α χ)
    (ho : ∀z∈T,Exact (J z) L 1)
    (hs : Settled ξ J T (a-b) (w-u) l α ψ) :
    Settled ξ J T a w l α (χ+47234*((l:ℤ)+1)*mass (a-b) (w-u)+ψ) := by
  obtain ⟨hl,hd,hi,c,hc,hc'⟩ := h
  obtain ⟨d,hp,hp'⟩ := hs
  have he := hc.finish (d:=d) hl ho (by rwa [hd,hi])
  rw [hd,hi,←mass_eq] at he
  refine ⟨_,he,?_⟩
  push_cast
  linarith only [hc',hp']

theorem repeat_step (ho : ∀z∈T,Exact (J z) L 1)
    (n : ℕ) (F : ℕ→ℕ→ℤ)
    (h : ∀i<n,Owes ξ J T L b u (a-i*b) (w-i*u) l α (F (a-i*b) (w-i*u)))
    (hs : Settled ξ J T (a-n*b) (w-n*u) l α ψ) :
    Settled ξ J T a w l α
      ((∑ i∈range n,(F (a-i*b) (w-i*u)+47234*((l:ℤ)+1)*mass (a-(i+1)*b) (w-(i+1)*u)))+ψ) := by
  induction n generalizing ψ with
  | zero => simpa using hs
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    apply ih (fun i hi => h i (by omega))
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.sub_sub,←Nat.sub_sub] at hs
    have he := (h n (by omega)).step ho hs
    rwa [Nat.sub_sub,Nat.sub_sub,←Nat.succ_mul,←Nat.succ_mul] at he

theorem settle_last (ξ : K→+*E) (J : K→Coord→E) (ht : T.Nonempty) (a w l α : ℕ) :
    Settled ξ J T a w l α (rudimentary l a w) :=
  ⟨_,finish_any ξ J ht l a w,by simp [mul_nonneg]⟩

end Pine71.Port
end
end PartP16LabelSteps

section PartP16LabelLump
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
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

def lump (r t n a w i j b u q B α : ℕ) : ℤ :=
  (B:ℤ)*sumN (a-i) (w-j) r t n-(B+α*(q:ℤ))*sumN (a-(i+b)) (w-(j+u)) r t n

theorem lump_eq (hr : 0<r) (ht : 0<t) (ha : n*r≤a) (hw : n*t≤w)
    (hi : i+b≤r) (hj : j+u≤t) (q B α : ℕ) :
    lump r t n a w i j b u q B α =
      ∑ k∈range n,price b u q B α (a-k*r-i) (w-k*t-j) := by
  rw [lump,shiftedN_eq hr ht ha hw (show i≤r by omega) (show j≤t by omega),
    shiftedN_eq hr ht ha hw hi hj,mul_sum,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp only [price,Nat.sub_sub,Nat.add_assoc]

def invoice (r t n a w l : ℕ) (x : ℤ) :=
  x+47234*((l:ℤ)+1)*sumN (a-r) (w-t) r t n

theorem installments (ho : ∀z∈T,Exact (J z) L 1)
    (hr : 0<r) (ht : 0<t) (ha : n*r≤a) (hw : n*t≤w)
    (F : ℕ→ℕ→ℤ)
    (h : ∀i<n,Owes ξ J T L r t (a-i*r) (w-i*t) l α (F (a-i*r) (w-i*t)))
    (hs : Settled ξ J T (a-n*r) (w-n*t) l α ψ)
    (he : χ=∑ i∈range n,F (a-i*r) (w-i*t)) :
    Settled ξ J T a w l α (invoice r t n a w l χ+ψ) := by
  rw [invoice,he,finalN_eq hr ht ha hw,mul_sum,←sum_add_distrib]
  exact repeat_step ho n F h hs

theorem duet (ho : ∀z∈T,Exact (J z) (L₁*L₂) 1) (h₁ : T₁⊆T) (h₂ : T₂⊆T)
    (hv : ∀z∈T₂,eval (J z) L₁≠0)
    (hr : 0<b+e) (ht : 0<u+v) (ha : n*(b+e)≤a) (hw : n*(u+v)≤w)
    (h : ∀ i<n,Owes ξ J T₁ L₁ b u (a-i*(b+e)) (w-i*(u+v)) l α
      (price b u q B α (a-i*(b+e)) (w-i*(u+v))))
    (g : ∀ i<n,Owes ξ J T₂ L₂ e v (a-i*(b+e)-b) (w-i*(u+v)-u) l α
      (price e v s A α (a-i*(b+e)-b) (w-i*(u+v)-u)))
    (hs : Settled ξ J T (a-n*(b+e)) (w-n*(u+v)) l α ψ) :
    Settled ξ J T a w l α (invoice (b+e) (u+v) n a w l
      (lump (b+e) (u+v) n a w 0 0 b u q B α + lump (b+e) (u+v) n a w b u e v s A α)+ψ) := by
  refine installments ho hr ht ha hw
    (fun x y => price b u q B α x y + price e v s A α (x-b) (y-u))
    (fun i hi => (h i hi).merge (g i hi) h₁ h₂ hv) hs ?_
  rw [lump_eq hr ht ha hw (by omega) (by omega),lump_eq hr ht ha hw (by omega) (by omega)]
  simp only [sum_add_distrib,Nat.sub_zero]

end Pine71.Port
end
end PartP16LabelLump

section PartP16LabelAhead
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

def delta (a w b u : ℕ) := (moment a w:ℤ)-moment (a-b) (w-u)

def midFast (n : ℕ) (f : ℕ → ℤ) :=
  interp n (bin n 2) (bin n 3) (bin n 4) (bin n 5) (f 0) (f 1) (f 2) (f 3) (f 4)

theorem midFast_eq (n : ℕ) (f : ℕ → ℤ) : midFast n f = mid n f := by
  simp only [midFast,bin,←Nat.choose_eq_descFactorial_div_factorial,mid]

def aheadSum (r t n a w i j b u : ℕ) :=
  (midFast n (fun k => drop (↑(a-i:ℕ)-k*(r:ℤ)) (↑(w-j:ℕ)-k*(t:ℤ)) b u)
    +200000000000000*n)/25920

def region (r t n a w i j b u : ℕ) :=
  a≤147500 ∧ w≤63000 ∧ w-j≤a-i ∧ w-j-u≤a-i-b ∧
  w-j-(n-1)*t≤a-i-(n-1)*r ∧ w-j-u-(n-1)*t≤a-i-b-(n-1)*r

instance : Decidable (region r t n a w i j b u) := by unfold region;infer_instance

theorem slide_le {x y k : ℕ} (h : x≤y) (h' : x-(n-1)*t≤y-(n-1)*r)
    (hy : (n-1)*r≤y) (hk : k<n) : x-k*t≤y-k*r := by
  rcases le_total r t with hrt|hrt
  · have := Nat.mul_le_mul_left k hrt;omega
  have he := Nat.mul_le_mul_right (r-t) (Nat.le_sub_one_of_lt hk)
  rw [Nat.mul_sub,Nat.mul_sub] at he
  omega

theorem aheadSum_le (ha : n*r≤a) (hw : n*t≤w)
    (hj : i+b≤r) (hk : j+u≤t) (ho : region r t n a w i j b u) :
    ∑ k∈range n, delta (a-k*r-i) (w-k*t-j) b u ≤ aheadSum r t n a w i j b u := by
  obtain ⟨ha',hw',h₀,h₁,h₂,h₃⟩ := ho
  rw [aheadSum,midFast_eq,drop_sum]
  apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<25920)).mpr
  rw [sum_mul]
  refine le_trans (sum_le_sum (g:=fun (k : ℕ) =>
    drop (↑(a-i:ℕ)-k*(r:ℤ)) (↑(w-j:ℕ)-k*(t:ℤ)) b u +200000000000000) ?_) ?_
  · intro k hK
    have hl := mem_range.mp hK
    have hm := Nat.mul_le_mul_right r hl
    have hn := Nat.mul_le_mul_right t hl
    rw [Nat.succ_mul] at hm hn
    have hv : (n-1)*r+r≤a := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤n)];exact ha
    have hp := slide_le h₀ h₂ (by omega) hl
    have hq := slide_le h₁ h₃ (by omega) hl
    rw [Nat.sub_right_comm a,Nat.sub_right_comm w,delta,Nat.sub_right_comm (a-i),Nat.sub_right_comm (w-j)]
    have dx := (flux_approx hp (by omega) (by omega)).1
    have dy := (flux_approx hq (by omega) (by omega)).2
    rw [Nat.cast_sub (show k*r≤a-i by omega),Nat.cast_sub (show k*t≤w-j by omega)] at dx
    rw [Nat.cast_sub (show k*r≤a-i-b by omega),Nat.cast_sub (show k*t≤w-j-u by omega),
      Nat.cast_sub (show b≤a-i by omega),Nat.cast_sub (show u≤w-j by omega),
      sub_right_comm (↑(a-i:ℕ):ℤ),sub_right_comm (↑(w-j:ℕ):ℤ)] at dy
    push_cast at dx dy
    unfold drop
    linarith only [dx,dy]
  · simp [sum_add_distrib,mul_comm]

end Flex

end Pine71.Port
end
end PartP16LabelAhead

section PartP16LabelFastDelta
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

namespace Rapid

def fluxN (a w : ℕ) : PairN :=
  forceN a fun a => forceN w fun w =>
  forceN (Nat.mul w w) fun z =>
  (Nat.mul (Nat.mul a z) (Nat.add (Nat.add (Nat.mul 360 z) (Nat.mul 3240 w)) 7200),
    Nat.mul (Nat.mul z w) (Nat.add (Nat.add (Nat.mul 162 z) (Nat.mul 1110 w)) 20))

theorem fluxN_eq (a w : ℕ) : amt (fluxN a w)=flux a w := by
  simp only [amt,fluxN,forceN_eq,flux,show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl,
    show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl]
  push_cast
  ring

def changeN (a w b u : ℕ) :=
  forceN a fun a => forceN w fun w =>
  plusN (fluxN a w) (flipN (fluxN (a-b) (w-u)))

theorem changeN_eq {k : ℕ} (ha : k*r+i+b≤a) (hw : k*t+j+u≤w) :
    amt (changeN (a-i-k*r) (w-j-k*t) b u) =
    drop (↑(a-i:ℕ)-k*(r:ℤ)) (↑(w-j:ℕ)-k*(t:ℤ)) b u := by
  simp only [changeN,forceN_eq,amt_plus,amt_flip,fluxN_eq,drop,
    Nat.cast_sub (show b≤a-i-k*r by omega),Nat.cast_sub (show u≤w-j-k*t by omega),
    Nat.cast_sub (show k*r≤a-i by omega),Nat.cast_sub (show k*t≤w-j by omega),Nat.cast_mul,sub_eq_add_neg]

def nextSum (r t n a w i j b u : ℕ) :=
  (amt (Tests.Eval.seriesFast n (fun k => changeN (a-i-k*r) (w-j-k*t) b u)) +
    200000000000000*n)/25920

theorem nextSum_eq (ha : n*r≤a) (hw : n*t≤w) (hi : i+b≤r) (hj : j+u≤t) :
    nextSum r t n a w i j b u = aheadSum r t n a w i j b u := by
  have he (k : ℕ) (hk : k<n) : amt (changeN (a-i-k*r) (w-j-k*t) b u) =
      drop (↑(a-i:ℕ)-k*(r:ℤ)) (↑(w-j:ℕ)-k*(t:ℤ)) b u := by
    have h₀ := (Nat.mul_le_mul_right r hk).trans ha
    have h₁ := (Nat.mul_le_mul_right t hk).trans hw
    rw [Nat.succ_mul] at h₀ h₁
    exact changeN_eq (by omega) (by omega)
  rw [nextSum,Tests.Eval.amt_seriesFast,aheadSum,midFast_eq,drop_sum,amt_series]
  · rw [sum_congr rfl fun k hk => he k (mem_range.mp hk)]
  intro k hk
  simp only [he (k+5) hk,he (k+4) (by omega),he (k+3) (by omega),he (k+2) (by omega),
    he (k+1) (by omega),he k (by omega)]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_mul,one_mul,←sub_sub]
  exact drop_step _ _ _ _ _ _
end Rapid

end Flex

end Pine71.Port
end
end PartP16LabelFastDelta

section PartP16LabelBatch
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

theorem blank (h : Owes ξ J T L b u a w l α χ) :
    Owes ξ J T L b u a w l 0 (χ+α*delta a w b u) := by
  obtain ⟨hl,hd,hi,c,hc,h⟩ := h
  refine ⟨hl,hd,hi,c,hc,?_⟩
  simp only [delta,Nat.cast_zero,zero_mul,add_zero,mul_sub]
  omega

def flatBill (b u q B α a w : ℕ) :=
  price b u q B α a w + α*delta a w b u

def batchBill (r t n a w i j b u q B α : ℕ) :=
  lump r t n a w i j b u q B α + (α:ℤ)*aheadSum r t n a w i j b u

theorem batchBill_ok (hr : 0<r) (ht : 0<t) (ha : n*r≤a) (hw : n*t≤w)
    (hi : i+b≤r) (hj : j+u≤t) (ho : region r t n a w i j b u ∨ α=0) :
    ∑ k∈range n,flatBill b u q B α (a-k*r-i) (w-k*t-j) ≤ batchBill r t n a w i j b u q B α := by
  simp only [batchBill,lump_eq hr ht ha hw hi hj,flatBill,sum_add_distrib,←mul_sum]
  apply add_le_add (le_refl _)
  rcases ho with h|rfl
  · exact mul_le_mul_of_nonneg_left (aheadSum_le ha hw hi hj h) (by omega)
  simp

theorem split_bill (ho : ∀z∈T,Exact (J z) (L₁*L₂) 1) (h₁ : T₁⊆T) (h₂ : T₂⊆T)
    (hv : ∀z∈T₂,eval (J z) L₁≠0)
    (hr : 0<b+e) (ht : 0<u+v) (ha : n*(b+e)≤a) (hw : n*(u+v)≤w)
    (h₀ : region (b+e) (u+v) n a w 0 0 b u ∨ α=0)
    (h₃ : region (b+e) (u+v) n a w b u e v ∨ β=0)
    (h : ∀ i<n,Owes ξ J T₁ L₁ b u (a-i*(b+e)) (w-i*(u+v)) l α
      (price b u q B α (a-i*(b+e)) (w-i*(u+v))))
    (g : ∀ i<n,Owes ξ J T₂ L₂ e v (a-i*(b+e)-b) (w-i*(u+v)-u) l β
      (price e v s A β (a-i*(b+e)-b) (w-i*(u+v)-u)))
    (hs : Settled ξ J T (a-n*(b+e)) (w-n*(u+v)) l 0 ψ) :
    Settled ξ J T a w l 0 (invoice (b+e) (u+v) n a w l
      (batchBill (b+e) (u+v) n a w 0 0 b u q B α + batchBill (b+e) (u+v) n a w b u e v s A β)+ψ) := by
  have he := installments ho hr ht ha hw
    (fun x y => flatBill b u q B α x y + flatBill e v s A β (x-b) (y-u))
    (fun i hi => (blank (h i hi)).merge (blank (g i hi)) h₁ h₂ hv) hs rfl
  obtain ⟨c,hc,hx⟩ := he
  refine ⟨c,hc,hx.trans ?_⟩
  rw [sum_add_distrib]
  unfold invoice
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  simpa only [Nat.sub_zero] using add_le_add
    (batchBill_ok (q:=q) (B:=B) hr ht ha hw (by omega) (by omega) h₀)
    (batchBill_ok (q:=s) (B:=A) hr ht ha hw (by omega) (by omega) h₃)

end Flex

end Pine71.Port
end
end PartP16LabelBatch

section PartP16LabelRoute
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
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

structure Spec where
  b : ℕ
  u : ℕ
  p : ℕ
  q : ℕ
  top : ℕ

structure Scale where
  blocks : ℕ
  stride : ℕ
  tilt : ℕ

def Scale.length (s : Scale) := s.blocks*s.stride-1
def Scale.slope (s : Scale) := (s.length+1)*s.tilt
def Scale.ok (s : Scale) := 0<s.blocks*s.stride ∧ s.length<2130706433

def Spec.cost (x : Spec) (s : Scale) (a w : ℕ) :=
  payout x.b x.u x.p a w x.top s.tilt s.stride s.blocks

def dues (x y : Spec) (s : Scale) (n a w : ℕ) :=
  let r := x.b+y.b
  let t := x.u+y.u
  invoice r t n a w s.length
    (lump r t n a w 0 0 x.b x.u x.q (x.cost s a w) s.slope +
       lump r t n a w x.b x.u y.b y.u y.q (y.cost s a w) s.slope)

def served (x y : Spec) (n a w : ℕ) :=
  0<n ∧ n*(x.b+y.b)≤a ∧ n*(x.u+y.u)≤w

instance (x y : Spec) (n a w : ℕ) : Decidable (served x y n a w) := by
  unfold served;infer_instance

def fareEnd (s : Scale) (a w : ℕ) : ℤ :=
  ((1069*s.length+47234*a)*((s.length+1)*massN a w):ℕ)

def total (x y : Spec) (s : Scale) : List ℕ→ℕ→ℕ→ℤ
  | [],a,w => fareEnd s a w
  | n::ns,a,w => if served x y n a w then dues x y s n a w +
      total x y s ns (a-n*(x.b+y.b)) (w-n*(x.u+y.u)) else fareEnd s a w

def cost (x y : Spec) (s : Scale) (ns : List ℕ) (a w : ℕ) :=
  (total x y s ns a w + s.slope*(momentAt a w:ℤ)).toNat

def profitablePair (x y : Spec) (s : Scale) (ns : List ℕ) (a w m : ℕ) :=
  s.ok ∧ x.b*a<2130706433 ∧ y.b*a<2130706433 ∧ Profitable a w s.length m (cost x y s ns a w)

instance (x y : Spec) (s : Scale) (ns : List ℕ) (a w m : ℕ) :
    Decidable (profitablePair x y s ns a w m) := by
  unfold profitablePair Scale.ok Profitable
  infer_instance

variable {X₀ X₁ : Spec} {σ : Scale}
structure Covers (fam : Family) (J : K→Coord→E) (T : Finset K)
    (L : JetRing E) (x : Spec) : Prop where
  full : Full fam J L x.b x.u T
  price : x.p ≤ T.card
  positive : 0<x.p
  regular : ∀z∈T,eval (J z) (pderiv 3 L)≠0
  low : x.q≤Banner.width L
  high : Banner.width L≤x.top

variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)


end Pine71.Port
end
end PartP16LabelRoute

section PartP16LabelBill
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 115000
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)
theorem Covers.bill (h : Covers fam J T L X₀) (g : Concrete k fam J) (hs : σ.ok)
    (ha : a≤A) (hw : w≤W) (hp : 0<W)
    (hd : X₀.b≤a) (hu : X₀.u≤w) (hm : X₀.b*A<2130706433) (ρ : K→+*k) :
    Owes ((lifted E).comp ρ) J T L X₀.b X₀.u a w σ.length σ.slope (Port.price X₀.b X₀.u X₀.q (X₀.cost σ A W) σ.slope a w) := by
  have hi : σ.length+1=σ.blocks*σ.stride := Nat.sub_add_cancel hs.1
  have hx : Admitted X₀.b X₀.u X₀.p a w (Banner.width L) σ.tilt (σ.length+1) (X₀.cost σ A W) :=
    Eq.mpr (congrArg (fun z => Admitted X₀.b X₀.u X₀.p a w (Banner.width L)
      σ.tilt z (X₀.cost σ A W)) hi)
      (payout_sound hp ha hw h.positive h.high X₀.b X₀.u σ.tilt σ.stride σ.blocks)

  have he := Port.owes h.full g h.regular hs.2 ((Nat.mul_le_mul_left X₀.b ha).trans_lt hm)
    hd hu h.price h.low hx ρ
  exact he

end Pine71.Port
end
end PartP16LabelBill

section PartP16LabelQuote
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)


def quote (x : Spec) (σ : Scale) (r t n a w i j : ℕ) : ℕ × ℕ :=
  if region r t n a w i j x.b x.u then
    let V := sumN (a-i) (w-j) r t n
    let R := sumN (a-(i+x.b)) (w-(j+x.u)) r t n
    let sumD := (aheadSum r t n a w i j x.b x.u).toNat
    chooseRate x.b x.u x.p a w x.top (V-R) (sumD-x.q*R) σ.stride σ.blocks
  else
    (payout x.b x.u x.p a w x.top 0 σ.stride σ.blocks,0)

theorem quote_region (x : Spec) (σ : Scale) (r t n a w i j : ℕ) :
    region r t n a w i j x.b x.u ∨ (quote x σ r t n a w i j).2=0 := by
  unfold quote
  split
  · exact Or.inl ‹_›
  exact Or.inr rfl

theorem quote_bill (h : Covers fam J T L X₀) (g : Concrete k fam J) (hs : σ.ok)
    (r t n i j : ℕ) (ha : a≤A) (hw : w≤W) (hp : 0<W)
    (hd : X₀.b≤a) (hu : X₀.u≤w) (hm : X₀.b*A<2130706433) (ρ : K→+*k) :
    let V := quote X₀ σ r t n A W i j
    Owes ((lifted E).comp ρ) J T L X₀.b X₀.u a w σ.length V.2
      (Port.price X₀.b X₀.u X₀.q V.1 V.2 a w) := by
  have hi : σ.length+1=σ.blocks*σ.stride := Nat.sub_add_cancel hs.1
  dsimp only [quote]
  split
  · apply Bills.owes h.full g h.regular hs.2 ((Nat.mul_le_mul_left X₀.b ha).trans_lt hm)
      hd hu h.price h.low
    rw [hi]
    exact charges_ok hp ha hw h.positive h.high _ _ _ _ _ _
  · have h₀ := payout_sound hp ha hw h.positive h.high X₀.b X₀.u 0 σ.stride σ.blocks
    rw [←hi] at h₀
    have hh := Port.owes h.full g h.regular hs.2 ((Nat.mul_le_mul_left X₀.b ha).trans_lt hm)
      hd hu h.price h.low h₀ ρ
    simp only [mul_zero] at hh
    exact hh

end Flex

end Pine71.Port
end
end PartP16LabelQuote

section PartP16LabelFastStep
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

namespace Rapid

theorem charges_off (p m n w q j r : ℕ) : (charges p m n w q 0 0 j r).2=0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have off (i : ℕ) : (optionRate p m n w q i 0 0).2=0 := by
      simp only [optionRate,forceN_eq,draw]
      split <;> simp [factor]
    rw [charges,addBlock]
    simp only [ih,off,zero_add,mul_zero]

def rates (x : Spec) (σ : Scale) (r t n a w i j : ℕ) :=
  if region r t n a w i j x.b x.u then
    let V := sumN (a-i) (w-j) r t n
    let R := sumN (a-(i+x.b)) (w-(j+x.u)) r t n
    let sd := (aheadSum r t n a w i j x.b x.u).toNat
    chooseRate x.b x.u x.p a w x.top (V-R) (sd-x.q*R) σ.stride σ.blocks
  else chooseRate x.b x.u x.p a w x.top 0 0 σ.stride σ.blocks

theorem rates_region (x : Spec) (σ : Scale) (r t n a w i j : ℕ) :
    region r t n a w i j x.b x.u ∨ (rates x σ r t n a w i j).2=0 := by
  unfold rates
  split
  · exact Or.inl ‹_›
  exact Or.inr (charges_off ..)

theorem rates_bill (h : Covers fam J T L X₀) (g : Concrete k fam J) (hs : σ.ok)
    (r t n i j : ℕ) (ha : a≤A) (hw : w≤W) (hp : 0<W)
    (hd : X₀.b≤a) (hu : X₀.u≤w) (hm : X₀.b*A<2130706433) (ρ : K→+*k) :
    let V := rates X₀ σ r t n A W i j
    Owes ((lifted E).comp ρ) J T L X₀.b X₀.u a w σ.length V.2
      (Port.price X₀.b X₀.u X₀.q V.1 V.2 a w) := by
  have hi : σ.length+1=σ.blocks*σ.stride := Nat.sub_add_cancel hs.1
  apply Bills.owes h.full g h.regular hs.2 ((Nat.mul_le_mul_left X₀.b ha).trans_lt hm)
    hd hu h.price h.low
  rw [hi]
  unfold rates
  split <;> exact charges_ok hp ha hw h.positive h.high _ _ _ _ _ _

def both {α : Type} (x : ℕ × ℕ) (fn : ℕ → ℕ → α) : α :=
  forceN x.1 fun a => forceN x.2 fun b => fn a b

def stratum (x : Spec) (σ : Scale) (r t n a w i j V R : ℕ) : ℤ :=
  if region r t n a w i j x.b x.u then
    let δ := nextSum r t n a w i j x.b x.u
    both (speedBill x.b x.u x.p a w x.top (V-R) (δ.toNat-x.q*R) σ.stride σ.blocks)
      fun B α => (B:ℤ)*V-(B+α*(x.q:ℤ))*R+(α:ℤ)*δ
  else
    ((speedBill x.b x.u x.p a w x.top 0 0 σ.stride σ.blocks).1:ℤ)*(V-(R:ℤ))

theorem stratum_eq (x : Spec) (σ : Scale)
    (ha : n*r≤a) (hw : n*t≤w) (hi : i+x.b≤r) (hj : j+x.u≤t) :
    stratum x σ r t n a w i j (sumN (a-i) (w-j) r t n) (sumN (a-(i+x.b)) (w-(j+x.u)) r t n) =
    let h := rates x σ r t n a w i j
    batchBill r t n a w i j x.b x.u x.q h.1 h.2 := by
  simp only [stratum,rates,both,bill_eq,batchBill,lump,forceN_eq,nextSum_eq ha hw hi hj]
  split
  · rfl
  simp only [chooseRate,charges_off,Nat.cast_zero,zero_mul,add_zero,mul_sub]

def sprint (x y : Spec) (σ : Scale) (n a w : ℕ) : ℤ :=
  forceN (x.b+y.b) fun r => forceN (x.u+y.u) fun t =>
  forceN (Tests.Eval.volumeFast a w r t n) fun V =>
  forceN (Tests.Eval.volumeFast (a-x.b) (w-x.u) r t n) fun R =>
  forceN (Tests.Eval.volumeFast (a-r) (w-t) r t n) fun M =>
  stratum x σ r t n a w 0 0 V R + stratum y σ r t n a w x.b x.u R M +
  47234*((σ.length:ℤ)+1)*M

theorem sprint_eq (x y : Spec) (σ : Scale) (hr : 0<x.b+y.b) (ht : 0<x.u+y.u)
    (ha : n*(x.b+y.b)≤a) (hw : n*(x.u+y.u)≤w) :
    sprint x y σ n a w =
    let r := x.b+y.b
    let t := x.u+y.u
    let h := rates x σ r t n a w 0 0
    let g := rates y σ r t n a w x.b x.u
    invoice r t n a w σ.length (batchBill r t n a w 0 0 x.b x.u x.q h.1 h.2 +
      batchBill r t n a w x.b x.u y.b y.u y.q g.1 g.2) := by
  have vol (a w) := Tests.Eval.volumeFast_eq a w n hr ht
  change ∀ a w,Tests.Eval.volumeFast a w (x.b+y.b) (x.u+y.u) n = sumN a w (x.b+y.b) (x.u+y.u) n at vol
  simp only [sprint,forceN_eq,vol,invoice]
  have h₀ := stratum_eq (i:=0) (j:=0) x σ ha hw (by omega) (by omega)
  simp only [Nat.sub_zero,zero_add] at h₀
  rw [h₀,stratum_eq y σ ha hw le_rfl le_rfl]
end Rapid

end Flex

end Pine71.Port
end
end PartP16LabelFastStep

section PartP16LabelDuet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 540000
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

theorem combined (x : Covers fam J T₁ L₁ X₀) (y : Covers fam J T₂ L₂ X₁)
    (hx : ∀z∈T₁,eval (J z) L₂≠0) (hy : ∀z∈T₂,eval (J z) L₁≠0)
    (g : Concrete k fam J) (hs : σ.ok)
    (h₀ : X₀.b*a<2130706433) (h₁ : X₁.b*a<2130706433)
    (ns : List ℕ) (w : ℕ) (ρ : K→+*k) :
    Settled ((lifted E).comp ρ) J (T₁∪T₂) a w σ.length σ.slope (total X₀ X₁ σ ns a w) := by
  have he : (T₁∪T₂).Nonempty := x.full.nonempty.mono subset_union_left
  have hz : ∀z∈T₁∪T₂,Exact (J z) (L₁*L₂) 1 := by
    intro z h
    rcases mem_union.mp h with h|h
    · exact (Exact.regular (x.full.vanishes _ h) (x.regular _ h)).mul (Exact.absent (hx _ h))
    exact (Exact.absent (hy _ h)).mul (Exact.regular (y.full.vanishes _ h) (y.regular _ h))
  have hr : 0<X₀.b+X₁.b := by
    have := x.full.degree_pos
    omega
  have ht : 0<X₀.u+X₁.u := by have := x.full.low;omega
  have base (a w) : Settled ((lifted E).comp ρ) J (T₁∪T₂) a w σ.length σ.slope (fareEnd σ a w) := by
    rw [fareEnd,massN_eq]; exact settle_last _ _ he _ _ _ _
  induction ns generalizing a w with
  | nil => exact base _ _
  | cons n ns ih =>
    rw [total]
    split
    · rename_i h
      obtain ⟨hn,ha,hw⟩ := h
      have hw' : 0<w := (Nat.mul_pos hn ht).trans_le hw
      have hb (i) (hi : i<n) : X₁.b ≤ a-i*(X₀.b+X₁.b)-X₀.b ∧ X₀.b ≤ a-i*(X₀.b+X₁.b) := by
        have h := (Nat.mul_le_mul_right (X₀.b+X₁.b) hi).trans ha
        rw [Nat.succ_mul] at h;omega
      have hu (i) (hi : i<n) : X₁.u ≤ w-i*(X₀.u+X₁.u)-X₀.u ∧ X₀.u ≤ w-i*(X₀.u+X₁.u) := by
        have h := (Nat.mul_le_mul_right (X₀.u+X₁.u) hi).trans hw
        rw [Nat.succ_mul] at h;omega
      have hnext := ih (a:=a-n*(X₀.b+X₁.b)) ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_lt h₀)
        ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_lt h₁) (w-n*(X₀.u+X₁.u))
      exact duet hz subset_union_left subset_union_right hy hr ht ha hw
        (fun i hi => x.bill g hs (Nat.sub_le ..) (Nat.sub_le ..) hw' (hb i hi).2 (hu i hi).2 h₀ ρ)
        (fun i hi => y.bill g hs ((Nat.sub_le ..).trans (Nat.sub_le ..))
          ((Nat.sub_le ..).trans (Nat.sub_le ..)) hw' (hb i hi).1 (hu i hi).1 h₁ ρ)
        hnext
    exact base _ _

theorem exclude_pair [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (x : Covers fam jets T₁ L₁ X₀) (y : Covers fam jets T₂ L₂ X₁)
    (hx : ∀z∈T₁,eval (jets z) L₂≠0) (hy : ∀z∈T₂,eval (jets z) L₁≠0)
    (g : Concrete k fam jets) {ns : List ℕ}
    (hv : profitablePair X₀ X₁ σ ns a w m) : False := by
  obtain ⟨hs,h₀,h₁,hf⟩ := hv
  obtain ⟨c,hc,he⟩ := combined x y hx hy g hs h₀ h₁ ns w ρ
  have ht : c≤Port.cost X₀ X₁ σ ns a w := by
    unfold Port.cost
    rw [momentAt_eq hf.1]
    omega
  exact impossible τ hf ((hc.larger ht).restrict (union_subset x.full.inside y.full.inside))

end Pine71.Port
end
end PartP16LabelDuet

section PartP16LabelCover
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

def clearCount (b u p e v : ℕ) :=
  (720*p-(Tests.fee b u b u+Tests.fee b u e v))/720

def allot (b u p e v q t : ℕ) : Spec :=
  ⟨b,u,clearCount b u p e v,q,t⟩

theorem cover_visible (h : Full fam J L₁ b u T₁) (g : Full fam J L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Setup fam J)
    (hp : p<T₁.card) (hn : 0<clearCount b u p e v)
    (hq : q≤Banner.width L₁) (ht : Banner.width L₁≤t) :
    Covers fam J (visible L₁ L₂ J T₁) L₁ (allot b u p e v q t) := by
  have he : ¬L₁∣L₂ := h.prime.irreducible.isRelPrime_iff_not_dvd.mp hc
  have hf : L₂∈flat.frame E e v := flat_mem.mpr ⟨g.degree.le,g.index.le⟩
  let V := (clearSet L₁ J T₁).filter (fun z => eval (J z) L₂=0)
  have hs : (V.card:ℚ) ≤ slice b u e v := by
    rcases V.eq_empty_or_nonempty with h₀|h₀
    · rw [h₀,card_empty,Nat.cast_zero];exact slice_pos h.low h.small e v
    have hu : V⊆T₁ := (filter_subset _ _).trans (filter_subset _ _)
    exact (h.restrict hu h₀).intersection hr hf he (fun z hz => (mem_filter.mp hz).2)
  have hd := h.singular hr
  have h₀ := Tests.fee_eq b u e v
  have h₁ := Tests.fee_eq b u b u
  unfold Layers.discard at hd
  have ha : 720*V.card ≤ Tests.fee b u e v := by
    have H : 720*(V.card:ℚ) ≤ (Tests.fee b u e v:ℚ) := by linarith only [hs,h₀]
    exact_mod_cast H
  have hb : 720*(T₁.filter fun z => eval (J z) (pderiv 3 L₁)=0).card ≤ Tests.fee b u b u := by
    have H : 720*((T₁.filter fun z => eval (J z) (pderiv 3 L₁)=0).card:ℚ) ≤
        (Tests.fee b u b u:ℚ) := by linarith only [hd,h₁]
    exact_mod_cast H
  have ht₀ : (T₁.filter fun z => eval (J z) (pderiv 3 L₁)=0).card+(clearSet L₁ J T₁).card=T₁.card := card_filter_add_card_filter_not (s:=T₁) (fun z => eval (J z) (pderiv 3 L₁)=0)
  have ht₁ : V.card+(visible L₁ L₂ J T₁).card=(clearSet L₁ J T₁).card := card_filter_add_card_filter_not (s:=clearSet L₁ J T₁) (fun z => eval (J z) L₂=0)
  have hm : clearCount b u p e v≤(visible L₁ L₂ J T₁).card := by
    unfold clearCount
    omega
  have hv : visible L₁ L₂ J T₁ ⊆ T₁ := (filter_subset _ _).trans (filter_subset _ _)
  exact ⟨h.restrict hv (card_pos.mp (hn.trans_le hm)),hm,hn,
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2,hq,ht⟩

def Worth (b u p e v n q t s r : ℕ) (σ : Scale) (ns : List ℕ) :=
  0<clearCount b u p e v ∧ 0<clearCount e v n b u ∧
  profitablePair (allot b u p e v q t) (allot e v n b u s r) σ ns 147500 63000 109872

instance (b u p e v n q t s r : ℕ) (σ : Scale) (ns : List ℕ) :
    Decidable (Worth b u p e v n q t s r σ ns) := by
  unfold Worth;infer_instance

theorem reject [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Full fam jets L₁ b u T₁) (g : Full fam jets L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Concrete k fam jets)
    (hp : p<T₁.card) (hn : n<T₂.card)
    (hq : q≤Banner.width L₁) (ht : Banner.width L₁≤t)
    (hs : s≤Banner.width L₂) (hw : Banner.width L₂≤r)
    {ns : List ℕ} (hV : Worth b u p e v n q t s r σ ns) : False := by
  obtain ⟨hl,hm,ho⟩ := hV
  exact exclude_pair τ (cover_visible h g hc hr.toSetup hp hl hq ht)
    (cover_visible g h hc.symm hr.toSetup hn hm hs hw)
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2) hr ho

end Pine71.Port
end
end PartP16LabelCover

section PartP16LabelBars
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 320000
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

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

def Bars (b u p e v n : ℕ) :=
  ∀q,3≤q → q≤u → ∀s,3≤s → s≤v → ∃ j r i t σ ns,j≤q ∧ q≤r ∧ i≤s ∧ s≤t ∧ Worth b u p e v n j r i t σ ns

theorem Bars.false_of [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Full fam jets L₁ b u T₁) (g : Full fam jets L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Concrete k fam jets)
    (hp : p<T₁.card) (hn : n<T₂.card) (hv : Bars b u p e v n) : False := by
  obtain ⟨_,_,_,_,_,_,h₀,h₁,h₂,h₃,hv⟩ :=
    hv _ (Plane.partial_width h.derivative) ((width_bound _).trans h.index.le)
      _ (Plane.partial_width g.derivative) ((width_bound _).trans g.index.le)
  exact reject τ h g hc hr hp hn h₀ h₁ h₂ h₃ hv

theorem Bars.rich [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H p) (g : Rich fam jets R G n)
    (hc : IsRelPrime (toE H) (toE G)) (hr : Concrete k fam jets)
    (hv : Bars H.totalDegree (Raw.index H) p G.totalDegree (Raw.index G) n) : False :=
  hv.false_of τ h.full g.full hc hr h.large g.large

end Pine71.Port
end
end PartP16LabelBars
