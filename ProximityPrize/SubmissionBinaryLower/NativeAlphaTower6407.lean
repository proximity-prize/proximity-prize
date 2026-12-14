import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))

private theorem sq_inj {u v : E} (h : u^2=v^2) : u=v :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (CharTwo.neg_eq _))

theorem odd_add (u v : E) : rationalOdd (u+v)=rationalOdd u+rationalOdd v := by
  apply sq_inj
  rw [add_pow_char _ _ 2]
  exact rationalDerivative_add u v

theorem odd_square_mul (l f : E) : rationalOdd (l^2*f)=l*rationalOdd f := by
  apply sq_inj
  rw [mul_pow]
  change rationalDerivative (l^2*f)=l^2*rationalDerivative f
  rw [rationalDerivative_mul,(rational_derivative_eq_zero_iff_square _).2 ⟨l,rfl⟩,zero_mul,zero_add]

theorem odd_product (u v : E) :
    rationalOdd (u*v)=rationalEven u*rationalOdd v+rationalOdd u*rationalEven v := by
  refine (rational_parts_of_form (a:=rationalEven u*rationalEven v+Xf*rationalOdd u*rationalOdd v) ?_).2
  conv_lhs => rw [rational_even_add_odd u,rational_even_add_odd v]
  rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring

noncomputable def alphaY (c yn yd : F[X]) : F[X] :=
  yn^4+yd^4*(X+c^2*X^2)

noncomputable def alphaG (l ν yn yd : F[X]) : F[X] := ν*yd+l*yn

/-- One reduced layer of the alpha tower. -/
structure AlphaLayer (c l ν M : F[X]) (f q : E) where
  num : F[X]
  den : F[X]
  den_ne : den≠0
  coprime : IsCoprime num den
  next : E
  next_ne : next≠0
  odd_eq : rationalOdd f=next*(ι den)^2
  even_eq : rationalEven f+ι c*Xf*rationalOdd f=next*(ι num)^2
  factor : f=next^2*ι (alphaY c num den)
  wronskian : q=next*(ι (alphaG l ν num den))^2
  locator : M*den^4=l^4*alphaY c num den+(alphaG l ν num den)^4

theorem alpha_layer {c l ν M : F[X]} (f q : E) (ln : l≠0)
    (loc : M=ν^4+l^4*(X+c^2*X^2)) (on : rationalOdd f≠0)
    (qform : q=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f)
    (flat : rationalDerivative (q*rationalOdd f)=0) :
    Nonempty (AlphaLayer c l ν M f q) := by
  let O := rationalOdd f
  let V := rationalEven f+ι c*Xf*O
  have oN : O≠0 := on
  have nl : ι l≠0 := fun h => ln ((IsFractionRing.injective F[X] E) (by simpa using h))
  obtain ⟨J,j⟩ := ratio_square_of_flat_product q O on flat
  change q=(ι l)^2*V+(ι ν)^2*O at qform
  have vr : ((J+ι ν)/ι l)^2=V/O := by
    rw [div_pow,add_pow_char _ _ 2,j,qform]
    field_simp [oN,nl]
    linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
  obtain ⟨yn,yd,ydn,cop,frac⟩ := common_fraction_representation ((J+ι ν)/ι l)
  have nd : ι yd≠0 := fun h => ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
  let f₁ := O/(ι yd)^2
  have odd : O=f₁*(ι yd)^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 nd)).symm
  rw [frac,div_pow] at vr
  have ve : V=f₁*(ι yn)^2 := by
    have v := (div_eq_div_iff (pow_ne_zero 2 nd) on).mp vr
    unfold f₁
    field_simp [nd]
    linear_combination -v
  have ev : rationalEven f=V+ι c*Xf*O := by
    dsimp [V]
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  refine ⟨⟨yn,yd,ydn,cop, f₁, div_ne_zero on (pow_ne_zero 2 nd), odd,ve,?_,?_,?_⟩⟩
  · calc
      f = (rationalEven f)^2+Xf*O^2 := rational_even_add_odd f
      _ = _ := by
        rw [ev,ve,odd]
        simp only [alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2]
        ring
  · change q=(ι l)^2*V+(ι ν)^2*O at qform
    rw [qform,ve,odd]
    simp only [alphaG,map_add,map_mul,add_pow_char _ _ 2]
    ring
  · rw [loc]
    have four (u v : F[X]) : (u+v)^4=u^4+v^4 := by
      simp only [show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
    simp only [alphaG,alphaY,four]
    linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])

theorem alpha_locator_odd {c l ν M : F[X]}
    (loc : M=ν^4+l^4*(X+c^2*X^2)) (f : E) :
    rationalOdd (ι M*f)=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f := by
  have m : ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2 := by
    rw [loc]
    simp only [map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
  obtain ⟨ev,od⟩ := rational_parts_of_form m
  rw [odd_product,ev,od]
  ring

/-- A vanishing first discriminant gives the second reduced layer. -/
theorem alpha_second {c l ν M : F[X]} {f q : E} (A : AlphaLayer c l ν M f q)
    (ln : l≠0) (loc : M=ν^4+l^4*(X+c^2*X^2))
    (un : rationalOdd A.next≠0)
    (flat : rationalOdd ((rationalEven A.next+ι c*Xf*rationalOdd A.next)*rationalOdd A.next)=0) :
    Nonempty (AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))) := by
  apply alpha_layer _ _ ln loc un (alpha_locator_odd loc A.next)
  let U := rationalOdd A.next
  let V := rationalEven A.next+ι c*Xf*U
  have z : rationalDerivative (V*U)=0 := by rw [rationalDerivative,flat,zero_pow (by decide)]
  rw [alpha_locator_odd loc]
  change rationalDerivative (((ι l)^2*V+(ι ν)^2*U)*U)=0
  have split : (((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2 := by ring
  rw [split,rationalDerivative_add,
    (rational_derivative_eq_zero_iff_square _).2 ⟨ι ν*U,rfl⟩,
    rationalDerivative_mul,(rational_derivative_eq_zero_iff_square _).2 ⟨ι l,rfl⟩,
    z,zero_mul,mul_zero,add_zero,add_zero]


theorem odd_mul_alphaY (c yn yd : F[X]) (f : E) :
    rationalOdd (f*ι (alphaY c yn yd)) =
      rationalOdd f*(ι yn)^2+(rationalEven f+ι c*Xf*rationalOdd f)*(ι yd)^2 := by
  have m : ι (alphaY c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2 := by
    simp only [alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
  obtain ⟨ev,od⟩ := rational_parts_of_form m
  rw [odd_product,ev,od]
  ring

theorem alpha_second_cross {c l ν M : F[X]} {f q : E}
    (A : AlphaLayer c l ν M f q)
    (B : AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))) :
    rationalOdd (A.next*ι (alphaY c A.num A.den))=
      B.next*(ι (A.num*B.den+B.num*A.den))^2 := by
  rw [odd_mul_alphaY,B.even_eq,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2]
  ring

theorem alpha_next_odd_ne {c l ν M : F[X]} {f q : E}
    (A : AlphaLayer c l ν M f q) (dn : rationalDerivative q≠0) :
    rationalOdd A.next≠0 := by
  intro h
  apply dn
  change (rationalOdd q)^2=0
  rw [A.wronskian,mul_comm A.next,odd_square_mul,h,mul_zero,zero_pow (by decide)]

theorem alpha_plane_odd {c l ν M : F[X]} {f q : E}
    (A : AlphaLayer c l ν M f q) (a b v v₀ R : E)
    (ab : a*b=ι M*f) (qn : q≠0)
    (line : v=v₀+(ι l)^2*ι M*a*R^2/q) :
    let G := ι (alphaG l ν A.num A.den)
    rationalOdd (b*v)=rationalOdd (b*v₀)+ι l*ι M*R/G*rationalOdd (A.next*ι (alphaY c A.num A.den)) ∧
    rationalOdd (a*v)=rationalOdd (a*v₀)+ι l*a*R/(A.next*G)*rationalOdd (ι M*A.next) := by
  let G := ι (alphaG l ν A.num A.den)
  have qeq : q=A.next*G^2 := A.wronskian
  have gn : G≠0 := fun h => qn (by rw [qeq,h,zero_pow (by decide),mul_zero])
  have wb : b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (alphaY c A.num A.den)) := by
    conv_lhs => rw [qeq]
    field_simp [A.next_ne,gn]
    have fEq : a*b=ι M*(A.next^2*ι (alphaY c A.num A.den)) := ab.trans (congrArg (ι M*·) A.factor)
    linear_combination ((ι l)^2*ι M*R^2)*fEq
  have wa : a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next) := by
    conv_lhs => rw [qeq]
    field_simp [A.next_ne,gn]
  constructor
  · rw [line,mul_add,odd_add,wb,odd_square_mul]
  · rw [line,mul_add,odd_add,wa,odd_square_mul]


omit [PerfectRing F 2] in
theorem alphaY_separable {c yn yd : F[X]} (cop : IsCoprime yn yd) :
    Separable (alphaY c yn yd) := by
  have der₄ (p : F[X]) : (p^4).derivative=0 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
    exact CharTwo.add_self_eq_zero _
  have der₂ (p : F[X]) : (p^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
  have der : (alphaY c yn yd).derivative=yd^4 := by
    simp only [alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
  have cop' : IsCoprime (alphaY c yn yd) (yd^4) := by
    obtain ⟨u,v,h⟩ : IsCoprime (yn^4) (yd^4) := cop.pow_left.pow_right
    refine ⟨u,v-u*(X+c^2*X^2),?_⟩
    unfold alphaY
    linear_combination h
  rw [separable_def,der]
  exact cop'

omit [PerfectRing F 2] in
theorem alphaY_squarefree {c yn yd : F[X]} (cop : IsCoprime yn yd) :
    Squarefree (alphaY c yn yd) :=
  (alphaY_separable cop).squarefree

theorem discriminant_zero_of_cross_zero (c yn yd : F[X]) (ydn : yd≠0) (f₁ : E)
    (Pzero : rationalOdd (f₁*ι (alphaY c yn yd))=0) :
    rationalOdd ((rationalEven f₁+ι c*Xf*rationalOdd f₁)*rationalOdd f₁)=0 := by
  let U := rationalOdd f₁
  let V := rationalEven f₁+ι c*Xf*U
  have nd : ι yd≠0 := fun h => ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
  rw [odd_mul_alphaY] at Pzero
  change U*(ι yn)^2+V*(ι yd)^2=0 at Pzero
  have h : V*(ι yd)^2=U*(ι yn)^2 :=
    ((eq_neg_of_add_eq_zero_left Pzero).trans (CharTwo.neg_eq _)).symm
  have s : V*U=(U*ι yn/ι yd)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 nd)).mpr
    linear_combination U*h
  exact (rational_parts_of_form (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2

omit [PerfectRing F 2] in
theorem alpha_phi_fourth {c l ν M yn yd : F[X]}
    (loc : M*yd^4=l^4*alphaY c yn yd+(alphaG l ν yn yd)^4)
    (R T : E) :
    (ι yd*R+ι (alphaG l ν yn yd)*T)^4+(ι l)^4*ι (alphaY c yn yd)*T^4 =
      (ι yd)^4*(R^4+ι M*T^4) := by
  have four (u v : E) : (u+v)^4=u^4+v^4 := by
    simp only [show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  have h := congrArg ι loc
  simp only [map_add,map_mul,map_pow] at h
  rw [four,mul_pow,mul_pow]
  linear_combination -T^4*h

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
