import ProximityPrize.SubmissionBinaryLower.PDCOrd47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
def invM047 (P Q R S T U V x y : F) : F := P^2*S+P^2*x+Q^3+Q*S+Q*x+R^2
def invM147 (P Q R S T U V x y : F) : F := P^5*S+P^4*T+P^3*Q^3+P^3*U+P^2*Q^2*R+P^2*Q*T+P^2*R*S+P^2*V+P*Q*R^2+Q*V+R^3+R*U
def invM247 (P Q R S T U V x y : F) : F := P^7*y+P^5*V+P^4*R*y+P^4*S^2+P^3*Q^2*T+P^3*R^3+P^2*R*V+P^2*T^2+P^2*T*y+P*Q^4*R+P*Q^2*V+P*R^2*T+P*R^2*y+Q^6+Q^2*R*T+Q^2*R*y+R^4+T*V+U^2+V*y

theorem lowerInv47 (a b c d e f g P Q R S T U V x y : F)
    (a1 : a=P) (a2 : b=P^2+Q) (a3 : c=P^3+R)
    (a4 : d=P^4+P^2*Q+Q^2+S)
    (a5 : e+d*P+c*Q+b*R+a*S+T=0)
    (a6 : f+e*P+d*Q+c*R+b*S+a*T+U=0)
    (a7 : g+f*P+e*Q+d*R+c*S+b*T+a*U+V=0) :
    b*(d+x)+c^2=invM047 P Q R S T U V x y ∧
    b*g+c*f=invM147 P Q R S T U V x y ∧
    (e+y)*g+f^2=invM247 P Q R S T U V x y := by
  subst a b c d
  have a5' : e=P^5+P^2*R+P*Q^2+T := by
    linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P^3*Q+P^2*R+P*Q^2+P*S+Q*R+T)
  subst e
  have a6' : f=P^6+P^4*Q+P^2*S+Q^3+R^2+U := by
    linear_combination a6-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2+P^2*S+P*T+Q^3+Q*S+R^2+U)
  subst f
  have a7' : g=P^7+P^4*R+P^2*T+P*R^2+Q^2*R+V := by
    linear_combination a7-CharTwo.two_eq_zero (R:=F)*(P^7+P^5*Q+P^4*R+P^3*S+P^2*Q*R+P^2*T+P*Q^3+P*R^2+P*U+Q^2*R+Q*T+R*S+V)
  subst g
  refine ⟨?_,?_,?_⟩
  · unfold invM047
    linear_combination CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2)
  · unfold invM147
    linear_combination CharTwo.two_eq_zero (R:=F)*(P^9+P^7*Q+P^6*R+P^4*Q*R+P^3*R^2+Q^3*R)
  · unfold invM247
    linear_combination CharTwo.two_eq_zero (R:=F)*(P^12+P^10*Q+P^9*R+P^8*Q^2+P^8*S+P^7*T+P^6*Q^3+P^6*Q*S+2*P^6*R^2+P^6*U+P^5*Q^2*R+P^4*Q^4+P^4*Q*R^2+P^4*Q*U+P^4*R*T+P^2*Q^3*S+P^2*Q^2*R^2+P^2*R^2*S+P^2*S*U+Q^3*R^2+Q^3*U+R^2*U)

theorem inverseMid47 (u a b c P Q R : F) (hu : u≠0)
    (a1 : a=P) (a2 : b=P^2+Q) (a3 : c=P^3+R) :
    weightA47 u a b c=Q/u+R ∧ weightB47 u a b=P/u+Q ∧ weightC47 u a=u⁻¹+P := by
  subst a b c
  unfold weightA47 weightB47 weightC47
  refine ⟨?_,?_,rfl⟩ <;> field_simp
  · linear_combination CharTwo.two_eq_zero (R:=F)*(P^2+u*P^3)
  · linear_combination CharTwo.two_eq_zero (R:=F)*(u*P^2)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
