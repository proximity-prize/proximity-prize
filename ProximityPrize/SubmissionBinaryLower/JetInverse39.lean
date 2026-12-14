import ProximityPrize.SubmissionBinaryLower.JetClear39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s y : Coeff F) (u : F) (d : Hasse F)

theorem inv_jets (du : d.d1 u≠0) (inv : g s u*g y u=1) :
    g1 s u*g y u+g s u*g1 y u=0 ∧
    g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0 ∧
    g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0 ∧
    g4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*g4 y u=0 := by
  obtain ⟨a,b,c,e⟩ := d.chain s u
  obtain ⟨f,g',h,i⟩ := d.chain y u
  obtain ⟨l,m,n,o⟩ := d.pow8 1
  rw [one_pow,←inv,d.m1,a,f] at l
  rw [one_pow,←inv,d.m2,a,b,f,g'] at m
  rw [one_pow,←inv,d.m3,a,b,c,f,g',h] at n
  rw [one_pow,←inv,d.m4,a,b,c,e,f,g',h,i] at o
  have v1 : g1 s u*g y u+g s u*g1 y u=0 := by
    apply mul_left_cancel₀ du
    linear_combination l
  have v2 : g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 du)
    linear_combination m-d.d2 u*v1
  have v3 : g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 du)
    linear_combination n-d.d3 u*v1-CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d2 u*g1 s u*g1 y u)
  refine ⟨v1,v2,v3,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 du)
  linear_combination o-d.d4 u*v1-d.d2 u^2*v2-d.d1 u^2*d.d2 u*v3-
    CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d3 u*g1 s u*g1 y u)

private theorem inv_terms (a b c d P Q R S : F)
    (l : a+P=0) (m : b+a*P+Q=0) (n : c+b*P+a*Q+R=0)
    (o : d+c*P+b*Q+a*R+S=0) :
    a=P ∧ b=P^2+Q ∧ c=P^3+R ∧ d=P^4+P^2*Q+Q^2+S := by
  have a1 : a=P := by linear_combination l-CharTwo.two_eq_zero (R:=F)*P
  subst a
  have b1 : b=P^2+Q := by linear_combination m-CharTwo.two_eq_zero (R:=F)*(P^2+Q)
  subst b
  have c1 : c=P^3+R := by linear_combination n-CharTwo.two_eq_zero (R:=F)*(P^3+P*Q+R)
  subst c
  exact ⟨rfl,rfl,rfl,by linear_combination o-CharTwo.two_eq_zero (R:=F)*(P^4+P^2*Q+Q^2+S+P*R)⟩

theorem inv_normal (du : d.d1 u≠0) (inv : g s u*g y u=1) (hs : g s u≠0) (hy : g y u≠0) :
    let a := g1 s u/g s u
    let b := g2 s u/g s u
    let c := g3 s u/g s u
    let e := g4 s u/g s u
    let P := g1 y u/g y u
    let Q := g2 y u/g y u
    let R := g3 y u/g y u
    let S := g4 y u/g y u
    a=P ∧ b=P^2+Q ∧ c=P^3+R ∧ e=P^4+P^2*Q+Q^2+S := by
  dsimp only
  obtain ⟨l,m,n,o⟩ := inv_jets s y u d du inv
  apply inv_terms
  · field_simp; linear_combination l
  · field_simp; linear_combination m
  · field_simp; linear_combination n
  · field_simp; linear_combination o

theorem inv_algebra (du : d.d1 u≠0) (inv : g s u*g y u=1) (hs : g s u≠0) (hy : g y u≠0)
    (un : u≠0) (A : F) :
    let P := g1 y u/g y u
    let Q := g2 y u/g y u
    let R := g3 y u/g y u
    let S := g4 y u/g y u
    psiV s u A=A^10*(R^2+Q^3+P^2*S+Q*S+(P^2+Q)*(1+u/g s u)/u^4) ∧
    auxV s u A=A^6*((P^2+Q)/u^2+(P*Q+R)/u+P*R+Q^2) := by
  dsimp only
  have p0 : psiV s u A = A^10*((g3 s u/g s u)^2+(g2 s u/g s u)*(g4 s u/g s u)+
      (g2 s u/g s u)*(1+u/g s u)/u^4) := by
    unfold psiV raw
    rw [low_eq]; field_simp; ring
  have a0 : auxV s u A = A^6*((1/u+g1 s u/g s u)*(g2 s u/g s u/u+g3 s u/g s u)+(g2 s u/g s u)^2) := by
    unfold auxV
    rw [alt_eq]; field_simp
  obtain ⟨l,m,n,o⟩ := inv_normal s y u d du inv hs hy
  rw [p0,a0,l,m,n,o,add_pow_char _ _ 2,add_pow_char _ _ 2]
  constructor
  · linear_combination CharTwo.two_eq_zero (R:=F)*(A^10*((g1 y u/g y u)^6+
      (g1 y u/g y u)^4*(g2 y u/g y u)+(g1 y u/g y u)^2*(g2 y u/g y u)^2))
  · linear_combination CharTwo.two_eq_zero (R:=F)*(A^6*((g1 y u/g y u)^3/u+(g1 y u/g y u)^4))
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
