import ProximityPrize.SubmissionBinaryLower.PDCShift47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def y7 (s : Coeff F) (u : F) : F := g3 (lower45 s) u / u^4

def weightA47 (u P Q R : F) := Q/u+R+P^2*(u⁻¹+P)
def weightB47 (u P Q : F) := P*(u⁻¹+P)+Q
def weightC47 (u P : F) := u⁻¹+P

def Bound47 (p : Place F) (A u P Q R S T U V : F) (n : ℤ) : Prop :=
  p.lb (A^24*((Q*S+R^2)*(weightA47 u P Q R)^3)) n ∧
  p.lb (A^24*((Q*V+R*U)*(weightB47 u P Q)^3)) n ∧
  p.lb (A^24*((T*V+U^2)*(weightC47 u P)^3)) n

private theorem eqs47 (u g G H I : F) (hu : u≠0) (hg : g≠0) :
    g^2*(g+u*G+u^2*H+u^3*I)+(g+u*G)^3 =
      u^3*g^3*weightA47 u (G/g) (H/g) (I/g) ∧
    g^2*(g+u*G+u^2*H)+g*(g+u*G)^2 =
      u^2*g^3*weightB47 u (G/g) (H/g) ∧
    g^2*(g+u*G)=u*g^3*weightC47 u (G/g) := by
  unfold weightA47 weightB47 weightC47
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · linear_combination CharTwo.two_eq_zero (R:=F)*(g^3+2*g^2*u*G+g*u^2*G^2)
  · linear_combination CharTwo.two_eq_zero (R:=F)*(g^2+g*u*G)

private theorem from_bound47 (p : Place F)
    (u g A a b c d e t G H I S T U V : F)
    (hu : u≠0) (hg : g≠0)
    (ha : a=u^2*H) (hb : b=u^3*I) (hc : c=u^4*S)
    (hd : d=u^5*T) (he : e=u^6*U) (ht : t=u^7*V)
    (hk : (a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e))
    (hl : (b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2))
    {n : ℤ} (h : Bound47 p A u (G/g) (H/g) (I/g) (S/g) (T/g) (U/g) (V/g) n) :
    p.lb (A^24/(u^15*g^11)*(((a*c+b^2)*(g^2*(g+u*G+a+b)+(g+u*G)^3)+
      (a*d+b*c)*(g^2*(g+u*G+a)+g*(g+u*G)^2)+(b*d+c^2)*g^2*(g+u*G))^3/(a*c+b^2)^2)) n := by
  rw [mul_assoc (b*d+c^2)]
  have heq : (a*c+b^2)^3=(a*c+b^2)^2*(a*c+b^2) := by ring
  refine triple47 p _ _ _ _ _ _ _ _ _ _ _ _ heq hk hl ?_ ?_ ?_
  · rw [ha,hb,hc,(eqs47 u g G H I hu hg).1]
    convert h.1 using 1
    field_simp
  · rw [ha,hb,he,ht,(eqs47 u g G H I hu hg).2.1]
    convert h.2.1 using 1
    field_simp
  · rw [hd,he,ht,(eqs47 u g G H I hu hg).2.2]
    convert h.2.2 using 1
    field_simp

theorem directC47 (p : Place F) (s : Coeff F) (u A : F) (hu : u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0)
    {n : ℤ} (h : Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
      (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) n) :
    p.lb (jetC47 s u A) n := by
  obtain ⟨z,zt⟩ := zeroG47 s u hu ns zero
  obtain ⟨_,_,_,hk,hl⟩ := components47 _ _ _ _ _ _ z zt
  have B : (s.b+1)^8=s.b^8+1 := by simpa using add_pow_char_pow s.b (1:F) 2 3
  have ga : s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8+u^4*s.e^8+u^5*s.h^8+
      u^6*s.i^8+u^7*s.j^8+u=g s u := by
    rw [B]
    unfold g c0 c1 c2 c3
    linear_combination CharTwo.two_eq_zero (R:=F)*u
  have g1a : u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u=u*g1 s u := by
    rw [B]
    unfold g1 c1 c3
    linear_combination CharTwo.two_eq_zero (R:=F)*u
  dsimp only [jetC47,scale47,rawP45,rawM47,VP45]
  rw [ga,g1a]
  refine from_bound47 p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hg ?_ ?_ ?_ ?_ ?_ ?_ hk hl h
  · unfold g2 c2 c3; ring
  · unfold g3 c3; ring
  · rw [y4,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g lower45 c0 c1 c2 c3
    simp only [zero_pow (by decide : 8≠0),mul_zero,add_zero]
  · rw [show u^5=u*u^4 by ring,mul_assoc u (u^4),y5,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g1 lower45 c1 c3
    simp only [zero_pow (by decide : 8≠0),mul_zero,add_zero]
    ring
  · rw [show u^6=u^2*u^4 by ring,mul_assoc (u^2) (u^4),y6,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g2 lower45 c2 c3
    simp only [zero_pow (by decide : 8≠0),mul_zero,add_zero]
    ring
  · rw [show u^7=u^3*u^4 by ring,mul_assoc (u^3) (u^4),y7,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g3 lower45 c3
    simp only [zero_pow (by decide : 8≠0),mul_zero,add_zero]

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
