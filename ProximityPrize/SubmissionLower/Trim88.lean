import ProximityPrize.SubmissionLower.Norm88
import ProximityPrize.SubmissionLower.Shrunk88
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial Slices88
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
variable {F:Type*} [Field F]

def Make88 (F:Type*) [Field F] (b j t:ℕ):Prop :=
  ∃ R:Jets F,R≠0 ∧ (shape4 R).b=b ∧ (shape4 R).j=j ∧ (shape4 R).t=t

private theorem productMake (F:Type*) [Field F] {b j t b' j' t':ℕ}
    (h:Make88 F b j t) (h':Make88 F b' j' t'):Make88 F (b+b') (j+j') (t+t'):=by
  obtain ⟨r,n,x,y,z⟩:=h
  obtain ⟨s,m,u,v,w⟩:=h'
  refine ⟨r*s,mul_ne_zero n m,?_⟩
  obtain ⟨a,c,d⟩:=shape4_mul_eq n m
  rw [a,c,d,x,y,z,u,v,w]
  exact ⟨rfl,rfl,rfl⟩

private theorem make_power (F:Type*) [Field F] (i:Fin 4) (n:ℕ):
    Make88 F n (n*i.val) (n*(if i=3 then 1 else 0)):=by
  have hn:(MvPolynomial.X i:Jets F)≠0:=X_ne_zero _
  have hx:(MvPolynomial.X i:Jets F).weightedTotalDegree (fun x : Fin 4=>x.val) = i.val:=by
    simp [weightedTotalDegree,support_X,Finsupp.weight_single]
  refine ⟨_,pow_ne_zero n hn,?_⟩
  have h:=powered88 hn n
  by_cases e:i=3
  · subst i
    simpa [shape4,hx] using h
  simpa [shape4,hx,e,degreeOf_X_of_ne,Ne.symm e] using h

private theorem scalar_make (F:Type*) [Field F] (b j t:ℕ)
    (hj:j≤2*b+t) (ht:3*t≤j):Make88 F b j t:=by
  let c:=(j-3*t)/2
  let d:=j-3*t-2*c
  let e:=b-c-d-t
  have x:=productMake F (productMake F (make_power F 0 e) (make_power F 1 d))
    (productMake F (make_power F 2 c) (make_power F 3 t))
  have p : e+d+(c+t)=b:=by unfold e d c;omega
  have q : d+(c*2+t*3)=j:=by unfold d c;omega
  simpa [p,q] using x

theorem trim_exact88 {f:Jets F} {b j lo hi:ℕ}
    (hb:b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hl:lo≤(shape4 f).t) (ht:(shape4 f).t≤hi) :
    Trims88 f b j lo hi:=by
  obtain ⟨R,n,x,y,z⟩:=scalar_make F ((shape4 f).b-b) 0 0 (by omega) (by omega)
  exact ⟨R,n,by omega,by omega,by omega,by omega⟩


def edge89 (m:ℕ):ℕ:=if m=368 then 69 else 63
def edgeB89 (m:ℕ):ℕ:=if m=368 then 23 else 21

def FitsJ88 (m a z b t:ℕ):Prop :=
  (a=edge89 m ∧ b=edgeB89 m ∧ edgeB89 m≤t) ∨
    (a<edge89 m ∧ a≤z ∧ b+(z-a+1)/2+5*z≤m ∧
      (3*t≥a ∨ (a=z ∧ t≥a/3) ∨ t≥(a+2)/3))

theorem trim_range88 {f:Jets F} {b a z t:ℕ}
    {m:ℕ} (cup:FitsJ88 m a z b t)
    (low:a≤(shape4 f).j) (high:a=edge89 m ∨ (shape4 f).j≤z)
    (hb:m≤(shape4 f).b +5*(shape4 f).j)
    (h1:(shape4 f).j≤2*(shape4 f).b+(shape4 f).t)
    (h2:3*(shape4 f).t≤(shape4 f).j) :
    Trims88 f b a 0 t:=by
  let db:=(shape4 f).b-b
  let dj:=(shape4 f).j-a
  let dt:=min (shape4 f).t (dj/3)
  have hg:=jbound86 f
  have he:b≤(shape4 f).b ∧ dj≤2*db+dt ∧ (shape4 f).t≤dt+t:=by
    unfold dt db dj
    unfold FitsJ88 edge89 edgeB89 at cup
    unfold edge89 at high
    by_cases hm:m=368
    · simp only [hm,ite_true] at cup high
      omega
    · simp only [hm,ite_false] at cup high
      omega
  obtain ⟨R,n,x,y,z⟩:=scalar_make F db dj dt he.2.1 (by unfold dt;omega)
  have he':dt≤(shape4 f).t:=min_le_left _ _
  refine ⟨R,n,?_,?_,?_,?_⟩
  · unfold db at x;omega
  · unfold dj at y;omega
  · omega
  · omega


theorem trim_both88 {f g:Jets F} {b j lo hi b' j' lo' hi':ℕ}
    (hf:f ≠0) (hg:g ≠0)
    (sf:Trims88 f b j lo hi) (sg:Trims88 g b' j' lo' hi')
    (d e:ℕ) :
    Trims88 (f^d*g^e) (d*b+e*b') (d*j+e*j') (d*lo+e*lo') (d*hi+e*hi'):=by
  obtain ⟨R,n,x,y,z,t⟩:=sf
  obtain ⟨V,m,a,c,k,l⟩:=sg
  refine ⟨R^d * V^e,mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ m),?_⟩
  obtain ⟨b₁,j₁,t₁⟩:=shape4_mul_eq (pow_ne_zero d n) (pow_ne_zero e m)
  obtain ⟨b₂,j₂,t₂⟩:=shape4_mul_eq (pow_ne_zero d hf) (pow_ne_zero e hg)
  obtain ⟨b₃,j₃,t₃⟩:=powered88 n d
  obtain ⟨b₄,j₄,t₄⟩:=powered88 m e
  obtain ⟨b₅,j₅,t₅⟩:=powered88 hf d
  obtain ⟨b₆,j₆,t₆⟩:=powered88 hg e
  have hb:=Nat.mul_le_mul_left d z
  have hc:=Nat.mul_le_mul_left d t
  have hd:=Nat.mul_le_mul_left e k
  have he:=Nat.mul_le_mul_left e l
  simp only [mul_add] at hb hc hd he
  rw [b₁,b₂,b₃,b₄,b₅,b₆,j₁,j₂,j₃,j₄,j₅,j₆,t₁,t₂,t₃,t₄,t₅,t₆]
  rw [←x,←y,←a,←c,mul_add,mul_add,mul_add,mul_add]
  omega

end
end Koala6979.Part41

