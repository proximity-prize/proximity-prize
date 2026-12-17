import ProximityPrize.SubmissionLower.Tri110
import ProximityPrize.SubmissionLower.Oct86Aux
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Research6966.SourceW110
open Polynomial
open scoped Polynomial
noncomputable section

variable {k : Type*} [CommRing k] [IsDomain k]
private abbrev Jets (k : Type*) [Semiring k] := k[X][X]
private abbrev Raw (k : Type*) [Semiring k] := k[X][X][X]

/-- The outer indeterminate records physical weight. Two independent tags in
the coefficient ring retain the ordinate and slope positions. -/
def encode (u v : ℕ) : Raw k →+* (Jets k)[X] :=
  let c : k →+* Jets k := C.comp C
  let phys : k[X] →+* (Jets k)[X] := mapRingHom c
  let y : (Jets k)[X] := monomial u (monomial 0 (monomial 1 (1:k)))
  let slope : (Jets k)[X] := monomial v (monomial 1 (monomial 0 (1:k)))
  eval₂RingHom (eval₂RingHom phys y) slope

private theorem encode_term (u v j i a : ℕ) (c : k) :
    encode u v (monomial j (monomial i (monomial a c))) =
      monomial (a+u*i+v*j) (monomial j (monomial i c)) := by
  simp only [encode,coe_eval₂RingHom,eval₂_monomial,coe_mapRingHom,map_monomial,
    RingHom.comp_apply,←monomial_zero_left,monomial_pow,monomial_mul_monomial,
    zero_mul,one_mul,one_pow,mul_one,zero_add,add_zero]

theorem coeff_encode (u v : ℕ) (P : Raw k) (n j i : ℕ) :
    (((encode u v P).coeff n).coeff j).coeff i =
      if u*i+v*j≤n then (((P.coeff j).coeff i).coeff (n-(u*i+v*j))) else 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add F G hF hG =>
    simp only [map_add,coeff_add,hF,hG];split <;> simp
  | monomial l F =>
    induction F using Polynomial.induction_on' with
    | add F G hF hG =>
      simp only [map_add,coeff_add,hF,hG];split <;> simp
    | monomial m F =>
      induction F using Polynomial.induction_on' with
      | add F G hF hG =>
        simp only [map_add,coeff_add,hF,hG];split <;> simp
      | monomial b c =>
        rw [encode_term]
        by_cases hj : l=j
        · subst l
          by_cases hi : m=i
          · subst m
            by_cases eq : b+u*i+v*j=n
            · subst n;simp [coeff_monomial,show u*i+v*j≤b+u*i+v*j by omega,
                            show b+u*i+v*j-(u*i+v*j)=b by omega]
            · by_cases le : u*i+v*j≤n
              · have ne : b≠n-(u*i+v*j) := by omega
                simp [coeff_monomial,eq,le,ne]
              · simp [coeff_monomial,eq,le]
          · by_cases t : b+u*m+v*j=n <;> simp [coeff_monomial,hi,t]
        · by_cases t : b+u*m+v*l=n <;> simp [coeff_monomial,hj,t]

theorem encode_injective (u v : ℕ) : Function.Injective (encode (k:=k) u v) := by
  intro F G eq
  ext j i a
  have converted:=congrArg (fun p : (Jets k)[X] => ((p.coeff (a+u*i+v*j)).coeff j).coeff i) eq
  simpa only [coeff_encode,ite_eq_left (show u*i+v*j≤a+u*i+v*j by omega),
    show a+u*i+v*j-(u*i+v*j)=a by omega] using converted

def weight (u v : ℕ) (P : Raw k) := (encode u v P).natDegree

theorem bounded_iff (u v W : ℕ) (P : Raw k) :
    (∀ j i a : ℕ, ((P.coeff j).coeff i).coeff a ≠ 0 → a+u*i+v*j ≤ W) ↔ weight u v P≤W := by
  constructor
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    ext j i
    rw [coeff_encode]
    split
    · rename_i hw
      by_contra ne
      have nonzero : ((P.coeff j).coeff i).coeff (n-(u*i+v*j))≠0 := by simpa using ne
      have := h j i _ nonzero
      omega
    · simp
  · intro h j i a nonzero
    by_contra! larger
    have vanish:=coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h larger)
    have z := congrArg (fun q:Jets k => (q.coeff j).coeff i) vanish
    apply nonzero
    simpa only [coeff_encode,ite_eq_left (show u*i+v*j≤a+u*i+v*j by omega),
      show a+u*i+v*j-(u*i+v*j)=a by omega,coeff_zero] using z

theorem weight_product (u v : ℕ) {F G : Raw k} (f:F≠0) (g:G≠0) :
    weight u v (F*G)=weight u v F+weight u v G := by
  simp only [weight,map_mul,natDegree_mul
    ((map_ne_zero_iff _ (encode_injective u v)).mpr f)
    ((map_ne_zero_iff _ (encode_injective u v)).mpr g)]

theorem order_iff (u v W : ℕ) (P : Raw k) :
    (∀ j i a : ℕ, a+u*i+v*j < W → ((P.coeff j).coeff i).coeff a = 0) ↔
    (Polynomial.X : (Jets k)[X])^W ∣ encode u v P := by
  refine Iff.trans ?_ (Polynomial.X_pow_dvd_iff (f := encode u v P) (n:=W)).symm
  constructor
  · intro h
    intro n hn
    ext j i
    rw [coeff_encode]
    split
    · exact h j i _ (by omega)
    · simp
  · intro h j i a small
    have z := congrArg (fun q:Jets k => (q.coeff j).coeff i) (h (a+u*i+v*j) small)
    simpa only [coeff_encode,ite_eq_left (show u*i+v*j≤a+u*i+v*j by omega),
      show a+u*i+v*j-(u*i+v*j)=a by omega,coeff_zero] using z

end
end Research6966.SourceW110
