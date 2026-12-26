-- ListGraph04
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelMarch
set_option linter.all false

set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

abbrev ListProjectivePair (φ : MvPolynomial (Fin 4) E →+* F) (b : f.Basis)
    (ι : K →+* E) (u : E) (G : Polynomial F) (x n : ℕ) :=
  Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n

namespace Orbit
variable (h : Orbit φ M d δ)
include h

theorem pair_list (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check_list d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ListProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv

end Orbit
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure ListReconstruction (φ : MvPolynomial Coord E →+* F) (basis : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (n x : ℕ) where
  deriv : Derivation ℤ F F
  orbit : Orbit φ M d deriv
  moving : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a
  clear : Fractions φ
  size : ℕ
  lower : basis.d ≤ size
  upper : size < x
  pair_list : ListProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
  left : sweep deriv pair_list.A = 0
  right : sweep deriv pair_list.B = 0

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

theorem ListRate.Valid.block (h : r.Valid a) (hk : k = 1000000)
    (hd : a ≤ x) (hx : x < r.x) (s : ℕ) :
    tariff a x k (x+a)*s+(2*x+k)*s ≤ k*(51000*s) := by
  rw [←add_mul,←mul_assoc]
  apply Nat.mul_le_mul_right
  obtain ⟨_,_,_,_,hh⟩ := h.charges
  have h1 := Nat.mul_le_mul hd hd
  have h2 := Nat.mul_le_mul hx.le hx.le
  unfold ListRate.wt at hh
  unfold tariff
  rw [←hk] at hh
  have he : k*51000 = 51000000000 := by rw [hk]
  rw [he]
  have h3 := Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
  rw [mul_comm k (x+a)]
  rw [show r.x+a+2 = (r.x+a)+2 from rfl,add_mul] at hh
  omega

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

def A := back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.A
def B := back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.B

include h in
theorem center (hu : d u = 1) : h.deriv (baseMap φ u) = 1 := by
  have he : h.deriv (baseMap φ u) = baseMap φ (d u) := h.orbit.base _
  rw [he,hu,map_one]

include h in
theorem fixed (hu : d u = 1) : coeffDer h.deriv h.A = 0 ∧ coeffDer h.deriv h.B = 0 :=
  let hf := back_scale_fixed (h.center hu) h.left
  ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩

include h in
theorem normalized : h.A.coeff h.pair_list.A.natDegree = 1 :=
  back_unit _ _ h.pair_list.nonzeroA

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

theorem mix_unit_list (b : f.Basis) (h : IsCoprime A B)
    (hf : ∀ i, χ (P1.node i) ≠ v)
    (hv : eval v (b.mixP χ A B) = z*eval v (b.mixQ χ A B)) :
    eval v (b.mixQ χ A B) ≠ 0 := by
  have hh : eval v (b.P.map χ) * eval v (b.S.map χ) -
      eval v (b.Q.map χ) * eval v (b.R.map χ) ≠ 0 := by
    rw [←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
      ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by
      rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (hf i).symm
  intro hq
  rw [hq,mul_zero] at hv
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
  have ha : eval v A = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.S.map χ) * hv - eval v (b.R.map χ) * hq
  have hb : eval v B = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.P.map χ) * hq - eval v (b.Q.map χ) * hv
  obtain ⟨x,y,he⟩ := h
  have he' := congrArg (eval v) he
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
  exact zero_ne_one he'

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

def num := b.mixP ((baseMap φ).comp ι) h.A h.B
def den := b.mixQ ((baseMap φ).comp ι) h.A h.B

theorem normalizer : h.pair_list.A.leadingCoeff⁻¹ ≠ 0 :=
  inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair_list.nonzeroA)

theorem coprime : IsCoprime h.A h.B :=
  back_coprime h.pair_list.gcd _ _ h.normalizer

theorem neA : h.A ≠ 0 := back_ne _ _ h.normalizer h.pair_list.nonzeroA

theorem neB : h.B ≠ 0 := back_ne _ _ h.normalizer h.pair_list.nonzeroB

theorem value (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.num = φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den := by
  have hh := b.source_generic ι u hf (φ:=φ)
    (ρ:=baseMap φ) (G:=M.flow d) (fun _ => rfl) h.orbit.denom
    (by rw [Motion.flow];exact h.moving) hn
  obtain ⟨G,hG⟩ := h.pair_list.contact
  have hc := congrArg (eval (0:F)) hG
  unfold row at hc
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
    hh.left,hh.right] at hc
  change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ))) * eval 0 h.pair_list.A +
    (eval 0 ((translate ι u b.R).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ))) * eval 0 h.pair_list.B = 0 at hc
  simp only [shifted_value] at hc
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
  linear_combination h.pair_list.A.leadingCoeff⁻¹ * hc

theorem unit (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.den ≠ 0 := by
  apply mix_unit_list _ h.coprime _ (h.value hf hn)
  intro i he
  apply hf i
  exact sub_eq_zero.mpr ((baseMap φ).injective he)

theorem constMap (hc : ∀ a,d (ι a) = 0) :
    ∀ a,h.deriv (((baseMap φ).comp ι) a) = 0 := by
  intro a
  have he : h.deriv (baseMap φ (ι a)) = baseMap φ (d (ι a)) := h.orbit.base _
  rw [RingHom.comp_apply,he,hc,map_zero]

theorem constants (hc : ∀ a,d (ι a) = 0) (hu : d u = 1) :
    coeffDer h.deriv h.num = 0 ∧ coeffDer h.deriv h.den = 0 := by
  obtain ⟨ha,hb⟩ := h.fixed hu
  constructor <;> simp only [num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
    coeffDer_map _ (h.constMap hc),smul_zero,zero_add]

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

structure ListPhysical (δ : Derivation ℤ F F) (v z : F) (P Q : Polynomial F) : Prop where
  deriv : δ v = 1
  left : coeffDer δ P = 0
  right : coeffDer δ Q = 0
  live : eval v Q ≠ 0
  value : eval v P = z * eval v Q
  num : P.natDegree ≤ 233408
  den : Q.natDegree ≤ 102332

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

theorem pair_deg :
    h.A.natDegree = h.pair_list.A.natDegree ∧ h.B.natDegree = h.pair_list.B.natDegree :=
  ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩

theorem fit (hx : x ≤ 36796) : Fit 131076 233408 h.num h.den := by
  let g := b.lift ((baseMap φ).comp ι)
  suffices h0 : Fit 131072 233404 h.num h.den by
    refine ⟨h0.num.trans (by decide), h0.den.imp_right (fun hx => ?_)⟩
    omega
  apply g.fitL.combine g.fitR h.A h.B
  · change b.a + h.A.natDegree ≤ _
    rw [h.pair_deg.1]
    have := b.leftSize
    have := h.pair_list.capA
    have := h.upper
    omega
  · change b.b + h.B.natDegree ≤ _
    rw [h.pair_deg.2]
    have := b.rightSize
    have := h.pair_list.capB
    have := h.upper
    omega

theorem physical (hc : ∀ a,d (ι a) = 0) (hu : d u = 1)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) (hx : x ≤ 36796) :
    ListPhysical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den := by
  obtain ⟨ha,hb⟩ := h.constants hc hu
  have hq := h.unit hf hn
  have hz : h.den ≠ 0 := fun he => hq (by rw [he,eval_zero])
  have hh := (h.fit hx).den.resolve_left hz
  exact ⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

variable {i j : ℕ}

theorem rawJet_degree_list (hp : P.natDegree ≤ 233408) (hq : Q.natDegree ≤ 102332)
    (i : ℕ) : (rawJet P Q i).natDegree ≤ 131076 + (i+1)*102332 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [rawJet,Nat.succ_mul]
    apply (natDegree_sub_le ..).trans
    have hd := natDegree_derivative_le (rawJet P Q i)
    have he := natDegree_derivative_le Q
    apply max_le
    · exact (natDegree_mul_le ..).trans (by omega)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
        (by omega))

theorem rawJet_value_list (h : ListPhysical δ v z P Q) (i : ℕ) :
    eval v (rawJet P Q i) = (δ^[i] z) * (eval v Q)^(i+1) := by
  induction i with
  | zero => rw [rawJet,pow_one,Function.iterate_zero_apply,h.value]
  | succ i ih =>
    have he := congrArg δ ih
    rw [const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
      Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    rw [rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
    push_cast
    ring

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

theorem ListPhysical.new_live (h : ListPhysical δ₀ v x P Q) : κ Q ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he =>
    h.live (by rw [he,eval_zero])

theorem ListPhysical.fresh_trajectory (h : ListPhysical δ₀ v x P Q) (hd : NaturalDeriv F δ) :
    ListPhysical δ (κ Polynomial.X) (κ P / κ Q) (P.map (lifted H)) (Q.map (lifted H)) := by
  refine ⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
    ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
  · rw [fresh_eval]
    exact h.new_live
  · rw [fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]

theorem ListPhysical.new_value (h : ListPhysical δ₀ v x P Q) (hd : NaturalDeriv F δ) (i : ℕ) :
    newJet H P Q i = δ^[i] (κ P / κ Q) := by
  have hh := rawJet_value_list (h.fresh_trajectory hd) i
  rw [←rawJet_map,fresh_eval,fresh_eval] at hh
  exact (div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh

theorem ListPhysical.same_jet (h : ListPhysical δ₀ v x P Q) (i : ℕ) :
    Same v (δ₀^[i] x) (newJet H P Q i) := by
  refine ⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
  · rw [eval_pow]
    exact pow_ne_zero _ h.live
  · rw [eval_pow]
    exact rawJet_value_list h i
  · rw [newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

variable {r : σ → ℕ} {N g : ℕ}

theorem ListPhysical.jet_cleared (h : ListPhysical δ₀ v x P Q) (i : ℕ) :
    Cleared δ₀ v Q (i+1) 131076 (δ₀^[i] x) (newJet H P Q i) :=
  ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree_list h.num h.den _,
    rawJet_value_list h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩

theorem clear_product_list [Fintype σ]
    (hc : ∀ j,Cleared δ₀ v Q (r j+1) 131076
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j))) (a : σ →₀ ℕ) :
    Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (131076*a.degree)
      (φ (∏ j,MvPolynomial.X j ^ a j)) (ψ (∏ j,MvPolynomial.X j ^ a j)) := by
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  have h := Cleared.prod (s:=univ) (fun j _ => (hc j).pow (a j))
  have he : a.degree = ∑ j,a j := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simp
  rw [Finsupp.weight_eq_sum,he]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [add_comm,mul_comm 131076]
  exact h

def ListSheet (r : σ → ℕ) (N g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  Height 131076 g R ∧ ∀ a ∈ R.support, a.degree+Finsupp.weight r a ≤ N

theorem clear_terms_list [Fintype σ] {R : MvPolynomial σ (Polynomial k)}
    (hc : ∀ p : Polynomial k,Cleared δ₀ v Q 0 p.natDegree
      (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
    (hv : ∀ j,Cleared δ₀ v Q (r j+1) 131076
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 102332)
    (h : ListSheet r N g R) :
    Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)) := by
  rw [MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
  refine Cleared.sum fun a ha => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_mul]
  have he := (hc (R.coeff a)).mul (clear_product_list hv a)
  rw [zero_add] at he
  exact (he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

structure ListOldPoint (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : ListPhysical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0))

variable [Algebra E H] [Algebra k F]
variable (h : ListOldPoint k φ δ₀ P Q) (hf : Fresh k F E H)

include h hf in
theorem ListOldPoint.specialize :
    RingHom.ker (newPoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
    rw [show newPoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (newPoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,newPoint_var]
    exact h.old.same_jet i

include h hf in
theorem ListOldPoint.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : ListSheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*102332,(i+1:F) ≠ 0) :
    newPoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms_list (φ:=φ)
    (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((newPoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,newPoint_var]
    exact h.old.jet_cleared _

end Aster71
end
end
