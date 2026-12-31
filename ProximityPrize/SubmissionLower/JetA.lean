import Mathlib.Tactic
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
noncomputable section
namespace Aster71.Jet
section
abbrev Slice(k:Type) [Field k]:=MvPolynomial (Fin 3) k
abbrev JetPoly(k:Type) [Field k]:=Polynomial (Slice k)

variable{k:Type} [Field k]

/-- The axes are U, W and Y respectively, with the two higher jet exponents fixed. -/
def Good(A L w l j:ℕ)(P:Slice k):Prop:=
 ∀d∈P.support,d 0+d 1+j≤A∧d 0+2*(d 1+j)≤L∧d 1+j≤w ∧
   d 2+2*d 0+d 1+2*j≤l+A∧d 2+2*d 0+2*d 1+2*j≤l+L

/-- Polynomials in x with coefficients in the ground field. -/
def liftX:Polynomial k →+* JetPoly k:=Polynomial.mapRingHom MvPolynomial.C

def axis(i:Fin 3):JetPoly k:=Polynomial.C (MvPolynomial.X i)

def plug(v:Fin 3→JetPoly k):JetPoly k →+* JetPoly k:=
 Polynomial.eval₂RingHom
  (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) v) Polynomial.X

def old(ν:ℕ):JetPoly k →+* JetPoly k:=
 plug (fun i=>if i=0 then axis 2+Polynomial.X^ν*axis 0 else axis i)

def shift(γ η:Polynomial k)(m:ℕ):JetPoly k →+* JetPoly k:=
 plug (fun i=>if i=1 then liftX γ*axis 2^2+liftX η*axis 0 +
   Polynomial.X^m*axis 1 else axis i)

def theta(γ η:Polynomial k):Slice k:=
 MvPolynomial.X 1-(MvPolynomial.C (γ.coeff 0)*MvPolynomial.X 2^2 +
   MvPolynomial.C (η.coeff 0)*MvPolynomial.X 0)

def Origin(A L w l:ℕ)(P:JetPoly k):Prop:=
 ∀s:ℕ, ∀d∈(P.coeff s).support,d 0+d 1≤A∧d 0+2*d 1≤L∧d 1≤w∧d 2≤l

end
section
open Finset
open scoped Classical Pointwise
set_option linter.all false
set_option maxHeartbeats 1600000
variable{k:Type} [Field k]{A L w l A' L' w' l' r j ν m:ℕ}
 {P Q:JetPoly k}{γ η:Polynomial k}
local notation "x" => (Polynomial.X : JetPoly k)
local notation "x₀" => (axis 0 : JetPoly k)
local notation "x₁" => (axis 1 : JetPoly k)
local notation "Y" => (axis 2 : JetPoly k)

theorem Origin.mono(hp:Origin A L w l P)
  (ha:A≤A')(hb:L≤L')(hc:w≤w')(hd:l≤l'):Origin A' L' w' l' P:=by
 intro s d h
 obtain⟨a,b,c,e⟩:=hp s d h
 exact⟨a.trans ha,b.trans hb,c.trans hc,e.trans hd⟩

theorem Origin.add(hp:Origin A L w l P)(hq:Origin A L w l Q):Origin A L w l (P+Q):=by
 intro s d h
 rw[Polynomial.coeff_add] at h
 exact(Finset.mem_union.mp (MvPolynomial.support_add h)).elim (hp s d) (hq s d)

theorem Origin.sub(hp:Origin A L w l P)(hq:Origin A L w l Q):Origin A L w l (P-Q):=by
 intro s d h
 rw[Polynomial.coeff_sub] at h
 exact(Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ h)).elim (hp s d) (hq s d)

theorem Origin.mul(hp:Origin A L w l P)(hq:Origin A' L' w' l' Q):
  Origin (A+A') (L+L') (w+w') (l+l') (P*Q):=by
 intro s d h
 rw[Polynomial.coeff_mul] at h
 obtain⟨e,_,he⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
 obtain⟨p,hp',q,hq',rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
 obtain⟨h₀,h₁,h₂,h₃⟩:=hp e.1 p hp'
 obtain⟨h₄,h₅,h₆,h₇⟩:=hq e.2 q hq'
 simp only[Finsupp.add_apply]
 omega

theorem Origin.sum{ι:Type}{I:Finset ι}{f:ι→JetPoly k}
  (h:∀i∈I,Origin A L w l (f i)):Origin A L w l (∑i∈I,f i):=by
 induction I using Finset.induction_on with
 | empty=>simp[Origin]
 | @insert i I hi ih=>
  rw[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun a ha=>h _ (mem_insert_of_mem ha))

theorem origin_liftX(g:Polynomial k):Origin 0 0 0 0 (liftX g):=by
 intro s d h
 change d∈((g.map MvPolynomial.C).coeff s).support at h
 rw[Polynomial.coeff_map] at h
 change d∈(MvPolynomial.monomial 0 (g.coeff s):Slice k).support at h
 have he:=Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
 subst d
 simp

theorem origin_x_pow(n:ℕ):Origin 0 0 0 0 (x^n):=by
 simpa[liftX] using origin_liftX (Polynomial.X^n:Polynomial k)

theorem Origin.pow(hp:Origin A L w l P)(n:ℕ):
  Origin (A*n) (L*n) (w*n) (l*n) (P^n):=by
 induction n with
 | zero=>simpa using (origin_x_pow 0 (k:=k))
 | succ n ih=>simpa only[pow_succ,Nat.mul_succ] using ih.mul hp

theorem origin_axis (i:Fin 3):Origin (if i=2 then 0 else 1)
  (if i=0 then 1 else if i=1 then 2 else 0) (if i=1 then 1 else 0)
  (if i=2 then 1 else 0) (axis i:JetPoly k):=by
 intro s d h
 simp only [axis,Polynomial.coeff_C] at h
 split_ifs at h with he
 · have hd:=Finset.mem_singleton.mp (show d∈{Finsupp.single i 1} by simpa only [MvPolynomial.support_X] using h)
   subst d
   fin_cases i <;> norm_num [Finsupp.single_apply]
 · simp at h

theorem origin_x₀:Origin 1 1 0 0 x₀:=origin_axis 0
theorem origin_x₁:Origin 1 2 1 0 x₁:=origin_axis 1
theorem origin_Y:Origin 0 0 0 1 Y:=origin_axis 2

@[simp] theorem plug_x (v:Fin 3→JetPoly k):plug v x=x:=by simp[plug]
@[simp] theorem plug_axis (v:Fin 3→JetPoly k) (i:Fin 3):plug v (axis i)=v i:=by
 simp[plug,axis]
@[simp] theorem plug_liftX (v:Fin 3→JetPoly k) (g:Polynomial k):plug v (liftX g)=liftX g:=by
 have he:(plug v).comp liftX=(liftX:Polynomial k →+* JetPoly k):=by
  ext c<;>simp[plug,liftX]
 exact DFunLike.congr_fun he g
@[simp] theorem old_x:old ν x=x:=plug_x _
@[simp] theorem old_x₀:old ν x₀=Y+x^ν*x₀:=by simp[old]
@[simp] theorem old_x₁:old ν x₁=x₁:=by simp[old]
@[simp] theorem old_Y:old ν Y=Y:=by simp[old]
@[simp] theorem old_liftX (g:Polynomial k):old ν (liftX g)=liftX g:=plug_liftX _ _
@[simp] theorem shift_x:shift γ η m x=x:=plug_x _
@[simp] theorem shift_x₀:shift γ η m x₀=x₀:=by simp[shift]
@[simp] theorem shift_x₁:shift γ η m x₁=liftX γ*Y^2+liftX η*x₀+x^m*x₁:=by simp[shift]
@[simp] theorem shift_Y:shift γ η m Y=Y:=by simp[shift]
@[simp] theorem shift_liftX (g:Polynomial k):shift γ η m (liftX g)=liftX g:=plug_liftX _ _


/-- A lift with a specified old order, leading coefficient, and additional vanishing. -/
def Realizes(ν:ℕ)(γ η:Polynomial k)(m A L w l r t:ℕ)(c:Slice k):Prop:=
 ∃P Q:JetPoly k,Origin A L w l P∧old ν P=x^r*Q ∧
  Q.coeff 0=c∧x^t∣shift γ η m Q

variable{p q:Slice k}{t t' r':ℕ}

theorem Realizes.mul(hp:Realizes ν γ η m A L w l r t p)
  (hq:Realizes ν γ η m A' L' w' l' r' t' q):
  Realizes ν γ η m (A+A') (L+L') (w+w') (l+l') (r+r') (t+t') (p*q):=by
 obtain⟨P,R,hP,hR,hr,hd⟩:=hp
 obtain⟨Q,S,hQ,hS,hs,he⟩:=hq
 refine⟨P*Q,R*S,hP.mul hQ,?_,?_,?_⟩
 · rw[map_mul,hR,hS,pow_add];ring
 · rw[Polynomial.mul_coeff_zero,hr,hs]
 · rw[map_mul,pow_add];exact mul_dvd_mul hd he

theorem Realizes.pow(hp:Realizes ν γ η m A L w l r t p)(n:ℕ):
  Realizes ν γ η m (A*n) (L*n) (w*n) (l*n) (r*n) (t*n) (p^n):=by
 obtain⟨P,R,hP,hR,hr,hd⟩:=hp
 refine⟨P^n,R^n,hP.pow n,?_,?_,?_⟩
 · rw[map_pow,hR,mul_pow,pow_mul]
 · rw[←hr,Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
   exact map_pow (Polynomial.evalRingHom 0) R n
 · rw[map_pow,pow_mul];exact pow_dvd_pow_of_dvd hd n

theorem Realizes.mono(hp:Realizes ν γ η m A L w l r t p)
  (ha:A≤A')(hb:L≤L')(hc:w≤w')(hd:l≤l')
  (hr:r≤r')(ht:t'≤t):Realizes ν γ η m A' L' w' l' r' t' p:=by
 obtain⟨P,R,hP,hR,h,e⟩:=hp
 refine⟨x^(r'-r)*P,R,?_,?_,h,(pow_dvd_pow _ ht).trans e⟩
 · simpa only[zero_add] using (origin_x_pow _).mul (hP.mono ha hb hc hd)
 · rw[map_mul,map_pow,old_x,hR,←mul_assoc,←pow_add,Nat.sub_add_cancel hr]

theorem Realizes.sum{ι:Type}{I:Finset ι}{f:ι→ Slice k}
  (h:∀i∈I,Realizes ν γ η m A L w l r t (f i)):
  Realizes ν γ η m A L w l r t (∑i∈I,f i):=by
 induction I using Finset.induction_on with
 | empty=>exact⟨0,0,by simp[Origin],by simp,by simp,by simp⟩
 | @insert i I hi ih=>
  obtain⟨P,R,hP,hR,hr,hd⟩:=h i (mem_insert_self ..)
  obtain⟨Q,S,hQ,hS,hs,he⟩:=ih fun a ha=>h _ (mem_insert_of_mem ha)
  exact⟨P+Q,R+S,hP.add hQ,by rw[map_add,hR,hS,mul_add],
   by rw[Polynomial.coeff_add,hr,hs,sum_insert hi],by rw[map_add];exact dvd_add hd he⟩


local notation "X₀" => (MvPolynomial.X 0 : Slice k)
local notation "X₁" => (MvPolynomial.X 1 : Slice k)
local notation "Y₀" => (MvPolynomial.X 2 : Slice k)

theorem realize_const(a:k):
  Realizes ν γ η m 0 0 0 0 0 0 (MvPolynomial.C a):=by
 refine⟨liftX (Polynomial.C a),liftX (Polynomial.C a),origin_liftX _,by simp,?_,by simp⟩
 simp[liftX]

theorem origin_diff:Origin 1 1 0 1 (x₀-Y):=
 (origin_x₀.mono Dp Dp Dp Dp).sub
  (origin_Y.mono Dp Dp Dp Dp)

theorem realize_U:Realizes ν γ η m 1 1 0 1 ν 0 X₀:=
 ⟨x₀-Y,x₀,origin_diff,by simp,by simp[axis],by simp⟩

theorem realize_W:Realizes ν γ η m 1 2 1 0 0 0 X₁:=
 ⟨x₁,x₁,origin_x₁,by simp,by simp[axis],by simp⟩

theorem realize_Y:Realizes ν γ η m 0 0 0 1 0 0 Y₀:=
 ⟨Y,Y,origin_Y,by simp,by simp[axis],by simp⟩

theorem realize_Y'(hν:0<ν):Realizes ν γ η m 1 1 0 0 0 0 Y₀:=by
 refine⟨x₀,Y+x^ν*x₀,origin_x₀,by simp,?_,by simp⟩
 simp[Polynomial.coeff_zero_eq_eval_zero,axis,zero_pow hν.ne']

@[simp] theorem liftX_at_zero (f:Polynomial k):
  (liftX f).eval 0=(MvPolynomial.C (f.coeff 0):Slice k):=by
 rw[←Polynomial.coeff_zero_eq_eval_zero]
 exact Polynomial.coeff_map _ _


theorem realize_theta(hν:0<ν)(hm:m≤ν):
  Realizes ν γ η m 1 2 1 1 ν m (theta γ η):=by
 let P:=x^ν*(x₁-liftX γ*Y*x₀)-liftX η*(x₀-Y)
 let Q:=x₁-liftX γ*Y*(Y+x^ν*x₀)-liftX η*x₀
 refine⟨P,Q,?_,?_,?_,?_⟩
 · have h₀:Origin 1 2 1 1 (x₁-liftX γ*Y*x₀):=
    (origin_x₁.mono Dp Dp Dp Dp).sub
     ((((origin_liftX γ).mul origin_Y).mul origin_x₀).mono
      Dp Dp Dp Dp)
   exact((origin_x_pow ν).mul h₀).sub (((origin_liftX η).mul origin_diff).mono
    Dp Dp Dp Dp)
 · simp[P,Q];ring
 · simp[Q,Polynomial.coeff_zero_eq_eval_zero,axis,zero_pow hν.ne',theta]
   ring
 · refine⟨x₁-liftX γ*Y*x^(ν-m)*x₀,?_⟩
   have he:x^ν=x^m*x^(ν-m):=by rw[←pow_add,Nat.add_sub_of_le hm]
   simp only[Q,map_mul,map_add,map_sub,map_pow,shift_x,shift_x₀,shift_x₁,shift_Y,shift_liftX]
   rw[he]
   ring


theorem realize_theta_Y(hν:0<ν)(hm:m≤ν):
  Realizes ν γ η m 2 2 1 1 ν m (Y₀*theta γ η):=by
 let P:=x^ν*(Y*x₁-liftX γ*Y*x₀^2)-liftX η*x₀*(x₀-Y)
 let Q:=Y*x₁-liftX γ*Y*(Y+x^ν*x₀)^2-liftX η*(Y+x^ν*x₀)*x₀
 refine⟨P,Q,?_,?_,?_,?_⟩
 · have h₀:Origin 2 2 1 1 (Y*x₁-liftX γ*Y*x₀^2):=
    ((origin_Y.mul origin_x₁).mono Dp Dp Dp Dp).sub
     ((((origin_liftX γ).mul origin_Y).mul (origin_x₀.pow 2)).mono
      Dp Dp Dp Dp)
   exact((origin_x_pow ν).mul h₀).sub ((((origin_liftX η).mul origin_x₀).mul origin_diff).mono
    Dp Dp Dp Dp)
 · simp[P,Q];ring
 · simp[Q,Polynomial.coeff_zero_eq_eval_zero,axis,zero_pow hν.ne',theta]
   ring
 · refine⟨Y*x₁-x^(ν-m)*x₀*(liftX γ*Y*(2*Y+x^ν*x₀)+liftX η*x₀),?_⟩
   have he:x^ν=x^m*x^(ν-m):=by rw[←pow_add,Nat.add_sub_of_le hm]
   simp only[Q,map_mul,map_add,map_sub,map_pow,shift_x,shift_x₀,shift_x₁,shift_Y,shift_liftX]
   rw[he]
   ring


theorem realize_term{q₀ i n:ℕ}(a:k)
  (hν:0<ν)(hm:m≤ν)(hl:A≤l)
  (ha:q₀+i+j≤A)(hb:q₀+2*(i+j)≤L)(hc:i+j≤w)
  (hd:n+2*q₀+i+2*j≤l+A)(he:n+2*q₀+2*i+2*j≤l+L):
  Realizes ν γ η m A L w l (ν*(q₀+j)) (m*j)
   (theta γ η^j*(MvPolynomial.C a*(X₀^q₀*X₁^i*Y₀^n))):=by
 let n₁:=min n (l-q₀-j)
 let n₂:=min j (n-n₁)
 let n₀:=n-n₁-n₂
 have hn:n=n₀+n₁+n₂:=by omega
 have hj:j-n₂+n₂=j:=by omega
 have hf:=(realize_const (ν:=ν) (γ:=γ) (η:=η) (m:=m) a).mul (realize_U.pow q₀)
 have hp:=(((((hf.mul (realize_W.pow i)).mul (realize_Y.pow n₁)).mul
  ((realize_Y' hν).pow n₀)).mul ((realize_theta hν hm).pow (j-n₂))).mul
  ((realize_theta_Y hν hm).pow n₂))
 simp only[zero_mul,one_mul,zero_add,add_zero] at hp
 have hz:=hp.mono (A':=A) (L':=L) (w':=w) (l':=l) (r':=ν*(q₀+j)) (t':=m*j)
  (by omega) (by omega) (by omega) (by omega)
  (by rw[←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left _ (by omega))
  (by rw[←Nat.mul_add,hj])
 convert hz using 1
 have ht:theta γ η^j=theta γ η^(j-n₂)*theta γ η^n₂:=by rw[←pow_add,hj]
 rw[mul_pow,hn,pow_add,pow_add,ht]
 ring




end
section
open Finset Module
open scoped Classical Pointwise
set_option linter.all false
set_option maxHeartbeats 1200000
variable{k:Type} [Field k]{A L w l r j ν m M:ℕ}
 {P Q:JetPoly k}{γ η:Polynomial k}
local notation "x" => (Polynomial.X : JetPoly k)

theorem Origin.smul(a:k)(hp:Origin A L w l P):Origin A L w l (a•P):=by
 intro s d h
 rw[Polynomial.coeff_smul] at h
 exact hp s d (MvPolynomial.support_smul h)

def source(k:Type)[Field k](A L w l:ℕ):Submodule k (JetPoly k) where
 carrier:={P | Origin A L w l P}
 add_mem':=fun hp hq=>Origin.add hp hq
 zero_mem':=by simp[Origin]
 smul_mem':=fun a _ h=>Origin.smul a h

@[simp] theorem mem_source:P∈source k A L w l↔Origin A L w l P:=Iff.rfl

@[simp] theorem plug_smul (v:Fin 3→JetPoly k) (c:k) (P:JetPoly k):
  plug v (c•P)=c•plug v P:=by
 have he (Q:JetPoly k):c•Q=liftX (Polynomial.C c)*Q:=by
  rw[Algebra.smul_def]
  congr 1
  simp[liftX]
 rw[he,he,map_mul,plug_liftX]

def atLocal(v:Fin 3→JetPoly k)(M:ℕ):Submodule k (JetPoly k) where
 carrier:={P | x^M∣plug v P}
 add_mem':=fun {P Q} h g=>by
  change x^M∣plug v (P+Q)
  rw[map_add]
  exact dvd_add h g
 zero_mem':=by simp
 smul_mem':=fun c P h=>by
  change x^M∣plug v (c•P)
  rw[plug_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right h _

@[simp] theorem mem_atLocal {v:Fin 3→JetPoly k}:
  P∈atLocal v M↔x^M∣plug v P:=Iff.rfl

def normalized(ν:ℕ)(γ η:Polynomial k)(m:ℕ):Fin 3→JetPoly k:=
 fun i=>shift γ η m (old ν (axis i))

@[simp] theorem plug_normalized (ν:ℕ) (γ η:Polynomial k) (m:ℕ) (P:JetPoly k):
  plug (normalized ν γ η m) P=shift γ η m (old ν P):=by
 have he:plug (normalized ν γ η m)=(shift γ η m).comp (old ν):=by
  ext a
  all_goals simp[normalized,shift,old,plug,axis]
 exact DFunLike.congr_fun he P

def localJets(D f₀ f₁ f₂:Polynomial k):Fin 3→JetPoly k:=
 ![axis 2+liftX D*axis 0,
  liftX f₀+liftX f₁*axis 2+liftX f₂*axis 2^2 +
  liftX D.derivative*axis 0+liftX D*axis 1,axis 2]

end
section
variable{k:Type} [Field k]
def dilute(ρ:ℕ):JetPoly k →+* JetPoly k:=
 plug (fun i=>if i=1 then Polynomial.X^ρ*axis 1 else axis i)

def normalizedScaled(ν:ℕ)(γ η:Polynomial k)(m ρ:ℕ):Fin 3→JetPoly k:=
 fun i=>shift γ η m (old ν (dilute ρ (axis i)))

@[simp] theorem plug_normalizedScaled (ν:ℕ) (γ η:Polynomial k) (m ρ:ℕ) (P:JetPoly k):
  plug (normalizedScaled ν γ η m ρ) P=shift γ η m (old ν (dilute ρ P)):=by
 have he:plug (normalizedScaled ν γ η m ρ)=((shift γ η m).comp (old ν)).comp (dilute ρ):=by
  ext a
  all_goals simp[normalizedScaled,shift,old,dilute,plug,axis]
 exact DFunLike.congr_fun he P

end
end Aster71.Jet
end
namespace Aster71.Jet
def layerSize(A L w l ν ρ r j:ℕ):ℕ:=
 ∑i∈Finset.range (w+1),if j≤ i then
  ∑q∈Finset.range (min (A-i) (L-2*i)+1),
   if ν*(q+j)+ρ*i≤r then
    l+min (A-i) (L-2*i)-2*q-(j-((A-i)-(L-2*i)))+1
   else 0
 else 0

end Aster71.Jet
noncomputable section
namespace Aster71.Jet
section
open Finset Module
open scoped Classical Pointwise
set_option linter.all false
set_option maxHeartbeats 1200000
variable{k:Type} [Field k]{A L w l r j ν m M ρ:ℕ}
 {P Q:JetPoly k}{γ η:Polynomial k}
local notation "x" => (Polynomial.X : JetPoly k)

def CanScale(ρ A L w l:ℕ)(P:JetPoly k):Prop:=
 ∃Q:JetPoly k,Origin A L w l Q∧dilute ρ Q=x^(ρ*w)*P

theorem CanScale.sum{ι:Type}{I:Finset ι}{f:ι→JetPoly k}
  (h:∀i∈I,CanScale ρ A L w l (f i)):CanScale ρ A L w l (∑i∈I,f i):=by
 induction I using Finset.induction_on with
 | empty=>exact⟨0,by simp[Origin],by simp⟩
 | @insert i I hi ih=>
  obtain⟨P,hP,h₀⟩:=h i (mem_insert_self ..)
  obtain⟨Q,hQ,h₁⟩:=ih fun a ha=>h _ (mem_insert_of_mem ha)
  exact⟨P+Q,hP.add hQ,by rw[map_add,h₀,h₁,sum_insert hi,mul_add]⟩

theorem origin_monoTerm{d:Fin 3 →₀ ℕ}(a:k)
  (hd:d 0+d 1≤A∧d 0+2*d 1≤L∧d 1≤w∧d 2≤l):
  Origin A L w l (Polynomial.C (MvPolynomial.monomial d a)):=by
 intro s e he
 rw[Polynomial.coeff_C] at he
 split_ifs at he
 · have h:=mem_singleton.mp (MvPolynomial.support_monomial_subset he)
   exact h.symm ▸ hd
 · simp at he


theorem dilute_monomial(ρ:ℕ)(a:k)(d:Fin 3 →₀ ℕ):
  dilute ρ (Polynomial.C (MvPolynomial.monomial d a)) =
   x^(ρ*d 1)*Polynomial.C (MvPolynomial.monomial d a):=by
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 simp only[map_mul,map_pow]
 rw[show(Polynomial.C (MvPolynomial.C a):JetPoly k)=liftX (Polynomial.C a) by simp[liftX]]
 change dilute ρ (liftX (Polynomial.C a)) *
  (dilute ρ (axis 0)^d 0*dilute ρ (axis 1)^d 1*dilute ρ (axis 2)^d 2)=_
 simp only[dilute,plug_liftX,plug_axis]
 norm_num[liftX,axis,pow_mul,mul_pow]
 ring

theorem canScale_of_origin(ρ:ℕ)(h:Origin A L w l P):CanScale ρ A L w l P:=by
 rw[Polynomial.as_sum_range_C_mul_X_pow P]
 apply CanScale.sum
 intro s _
 rw[MvPolynomial.as_sum (P.coeff s),map_sum,Finset.sum_mul]
 apply CanScale.sum
 intro d hd
 let t:=ρ*w-ρ*d 1
 let C:=Polynomial.C (MvPolynomial.monomial d ((P.coeff s).coeff d))
 refine⟨x^t*C*x^s,?_,?_⟩
 · simpa only[zero_add,add_zero] using
    (((origin_x_pow t).mul (origin_monoTerm ((P.coeff s).coeff d) (h s d hd))).mul (origin_x_pow s))
 · have he:dilute ρ x=x:=plug_x _
   simp only[C,map_mul,map_pow,he,dilute_monomial]
   have ht:ρ*w=t+ρ*d 1:=(Nat.sub_add_cancel (Nat.mul_le_mul_left _ (h s d hd).2.2.1)).symm
   rw[ht,pow_add]
   ring


def Meets(ν ρ:ℕ)(γ η:Polynomial k)(m A L w l r M:ℕ)(p:Slice k):Prop:=
 ∃P:JetPoly k,Origin A L w l P∧x^r∣old ν (dilute ρ P) ∧
  (old ν (dilute ρ P)).coeff r=p∧x^M∣shift γ η m (old ν (dilute ρ P))

variable{p:Slice k}

theorem meets_of_realizes{w' r' t:ℕ}(hw:w'≤w)(hr:ρ*w'+r'≤r)
  (ht:M≤r+t)(hp:Realizes ν γ η m A L w' l r' t p):
  Meets ν ρ γ η m A L w l r M p:=by
 obtain⟨P,Q,hP,hQ,hq,hd⟩:=
  hp.mono le_rfl le_rfl le_rfl le_rfl (show r'≤r-ρ*w' by omega) le_rfl
 obtain⟨R,hR,he⟩:=canScale_of_origin ρ hP
 have ho:old ν (dilute ρ R)=x^r*Q:=by
  rw[he,map_mul,map_pow,old_x,hQ,←mul_assoc,←pow_add]
  rw[show ρ*w'+(r-ρ*w')=r by omega]
 refine⟨R,hR.mono le_rfl le_rfl hw le_rfl,⟨Q,ho⟩,?_,?_⟩
 · rw[ho,Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,hq]
 · rw[ho,map_mul,map_pow,shift_x]
   exact(pow_dvd_pow _ ht).trans (by rw[pow_add];exact mul_dvd_mul dvd_rfl hd)


theorem Meets.sum{ι:Type}{I:Finset ι}{f:ι→ Slice k}
  (h:∀i∈I,Meets ν ρ γ η m A L w l r M (f i)):
  Meets ν ρ γ η m A L w l r M (∑i∈I,f i):=by
 induction I using Finset.induction_on with
 | empty=>exact⟨0,by simp[Origin],by simp,by simp,by simp⟩
 | @insert i I hi ih=>
  obtain⟨P,hP,h₀,h₁,h₂⟩:=h i (mem_insert_self ..)
  obtain⟨Q,hQ,g₀,g₁,g₂⟩:=ih fun a ha=>h _ (mem_insert_of_mem ha)
  refine⟨P+Q,hP.add hQ,?_,?_,?_⟩
  · rw[map_add,map_add];exact dvd_add h₀ g₀
  · rw[map_add,map_add,Polynomial.coeff_add,h₁,g₁,sum_insert hi]
  · rw[map_add,map_add,map_add];exact dvd_add h₂ g₂

theorem meets_scaled(hν:0<ν)(hm:m≤ν)(hl:A≤l)
  (hr:∀d∈p.support,ν*(d 0+j)+ρ*(d 1+j)≤r)
  (hj:M≤r+m*j)(hp:Good A L w l j p):
  Meets ν ρ γ η m A L w l r M (theta γ η^j*p):=by
 rw[MvPolynomial.as_sum p,Finset.mul_sum]
 apply Meets.sum
 intro d hd
 obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=hp d hd
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 exact meets_of_realizes (r':=ν*(d 0+j)) h₂ (by rw[Nat.add_comm];exact hr d hd) hj
  (realize_term _ hν hm hl h₀ h₁ le_rfl h₃ h₄)

end
section
open Module Submodule
open scoped Classical Pointwise
set_option linter.all false
set_option maxHeartbeats 1500000

section Linear
variable{k E G H:Type} [Field k][AddCommGroup E][Module k E]
 [AddCommGroup G][Module k G][AddCommGroup H][Module k H]

/-- Images of a single domain with equal kernels have the same dimension. -/
theorem matching(S:Submodule k E)(f:E →ₗ[k] G)(g:E →ₗ[k] H)
  (he:∀a∈S,f a=0↔g a=0):
  Nonempty ((S.map f) ≃ₗ[k] (S.map g)):=by
 have hh:LinearMap.ker (f.domRestrict S)=LinearMap.ker (g.domRestrict S):=by
  ext a
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact he _ a.prop
 rw[←LinearMap.range_domRestrict,←LinearMap.range_domRestrict]
 exact⟨(f.domRestrict S).quotKerEquivRange.symm.trans
  ((Submodule.quotEquivOfEq _ _ hh).trans (g.domRestrict S).quotKerEquivRange)⟩

/-- For nested tests U ≤ V, the extra codimension is the residual test on S ∩ V. -/
theorem nested(U V S:Submodule k E)(hu:U≤V)
  [Module.Finite k (S.map V.mkQ)][Module.Finite k ((S⊓V:Submodule k E).map U.mkQ)]:
  Module.Finite k (S.map U.mkQ) ∧
   finrank k (S.map U.mkQ)=finrank k (S.map V.mkQ) +
    finrank k ((S⊓V:Submodule k E).map U.mkQ):=by
 let f:=U.mapQ V (LinearMap.id:E →ₗ[k] E) (by simpa using hu)
 let T:=S.map U.mkQ
 let g:=f.domRestrict T
 have hf (a:E):f (U.mkQ a)=V.mkQ a:=rfl
 have hR:LinearMap.range g=S.map V.mkQ:=by
  rw[show g=f.domRestrict T from rfl,LinearMap.range_domRestrict]
  unfold T
  rw[←Submodule.map_comp]
  rfl

 have hK:(LinearMap.ker g).map T.subtype=(S⊓V:Submodule k E).map U.mkQ:=by
  ext y
  constructor
  · rintro ⟨⟨z,hz⟩,h,rfl⟩
    obtain⟨a,ha,rfl⟩:=hz
    exact⟨a,⟨ha,by
     change a∈V
     rw[←V.ker_mkQ,LinearMap.mem_ker]
     exact(LinearMap.mem_ker.mp h:g _=0)⟩,rfl⟩
  · rintro ⟨a,⟨ha,hv⟩,rfl⟩
    refine⟨⟨U.mkQ a,⟨a,ha,rfl⟩⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    change V.mkQ a=0
    rwa[←LinearMap.mem_ker,V.ker_mkQ]
 haveI hRange:Module.Finite k (LinearMap.range g):=by rw[hR];infer_instance
 haveI hMap:Module.Finite k ((LinearMap.ker g).map T.subtype):=by rw[hK];infer_instance
 haveI hKer:Module.Finite k (LinearMap.ker g):=by
  let b:LinearMap.ker g →ₗ[k] (LinearMap.ker g).map T.subtype:=
   (T.subtype.comp (LinearMap.ker g).subtype).codRestrict _
    (fun a=>⟨a,a.prop,rfl⟩)
  refine Module.Finite.of_injective b ?_
  intro u v h
  have he:=congrArg Subtype.val h
  apply Subtype.ext
  apply Subtype.ext
  exact he
 haveI hQuot:Module.Finite k (T ⧸ LinearMap.ker g):=
  Module.Finite.equiv g.quotKerEquivRange.symm
 haveI hT:Module.Finite k T:= .of_submodule_quotient (LinearMap.ker g)
 refine⟨hT,?_⟩
 rw[←hR,←hK,Submodule.finrank_map_subtype_eq]
 exact g.finrank_range_add_finrank_ker.symm

end Linear


section Layers
variable{k:Type} [Field k]{ν ρ r:ℕ}
local notation "x" => (Polynomial.X : JetPoly k)

def unshifted(ν ρ:ℕ):Fin 3→JetPoly k:=fun i=>old ν (dilute ρ (axis i))

@[simp] theorem plug_unshifted (ν ρ:ℕ) (P:JetPoly k):
  plug (unshifted ν ρ) P= old ν (dilute ρ P):=by
 have he:plug (unshifted (k:=k) ν ρ)=(old ν).comp (dilute ρ):=by
  ext a
  all_goals simp[unshifted,old,dilute,plug,axis]
 exact DFunLike.congr_fun he P

def startCoeff(v:Fin 3→JetPoly k)(r:ℕ):JetPoly k →ₗ[k] Slice k where
 toFun P:=(plug v P).coeff r
 map_add' P Q:=by simp
 map_smul' c P:=by simp

def front(S:Submodule k (JetPoly k))(v:Fin 3→JetPoly k)(r:ℕ):=
 (S⊓atLocal v r:Submodule k (JetPoly k)).map (startCoeff v r)

theorem iterate_rank(S:Submodule k (JetPoly k))(v:Fin 3→JetPoly k)(M:ℕ)
  (hf:∀r<M,Module.Finite k (front S v r)):
  Module.Finite k (S.map (atLocal v M).mkQ) ∧
   finrank k (S.map (atLocal v M).mkQ)= ∑r∈Finset.range M,finrank k (front S v r):=by
 induction M with
 | zero=>
  have hz:S.map (atLocal v 0).mkQ= ⊥ := by
   apply eq_bot_iff.mpr
   rintro _ ⟨a,_,rfl⟩
   rw[Submodule.mem_bot,←LinearMap.mem_ker,Submodule.ker_mkQ]
   simp
  rw[hz]
  exact⟨inferInstance,by simp⟩
 | succ M ih=>
  obtain⟨hF,hR⟩:=ih (fun r hr=>hf r (by omega))
  let U:=atLocal v (M+1)
  let V:=atLocal v M
  have hle:U≤V:=fun a ha=>(pow_dvd_pow _ (show M≤M+1 by omega)).trans ha

  have hg (a:JetPoly k) (ha:a∈S⊓V):
    U.mkQ a=0↔startCoeff v M a=0:=by
   rw[←LinearMap.mem_ker,Submodule.ker_mkQ]
   change x^(M+1)∣plug v a↔(plug v a).coeff M=0
   have hh:x^M∣plug v a:=ha.2
   rw[Polynomial.X_pow_dvd_iff]
   constructor
   · exact fun h=>h M (by omega)
   · intro h d hd
     rcases Nat.eq_or_lt_of_le (show d≤M by omega) with rfl|hl
     · exact h
     · exact Polynomial.X_pow_dvd_iff.mp hh d hl
  obtain⟨e⟩:=matching (S⊓V) U.mkQ (startCoeff v M) hg
  haveI hL:Module.Finite k ((S⊓V:Submodule k (JetPoly k)).map (startCoeff v M)):=
   hf M (by omega)
  haveI hJ:Module.Finite k ((S⊓V:Submodule k (JetPoly k)).map U.mkQ):=
   Module.Finite.equiv e.symm
  obtain⟨hf',he⟩:=nested U V S hle
  refine⟨hf',?_⟩
  rw[Finset.sum_range_succ,←hR]
  exact he.trans (congrArg (finrank k (S.map V.mkQ) + ·) e.finrank_eq)

end Layers
end
section
open Finset Module
open scoped Classical Pointwise
set_option linter.all false
set_option maxHeartbeats 1600000
variable{k:Type} [Field k]{A L w l ν ρ r j i q n:ℕ}

abbrev Exp:=Fin 3 →₀ ℕ
def powers(i q n:ℕ):Exp:=
 Finsupp.single 0 q+Finsupp.single 1 i+Finsupp.single 2 n

@[simp] theorem powers0:powers i q n 0=q:=by simp[powers,Finsupp.single_apply]
@[simp] theorem powers1:powers i q n 1=i:=by simp[powers,Finsupp.single_apply]
@[simp] theorem powers2:powers i q n 2=n:=by simp[powers,Finsupp.single_apply]
@[simp] theorem powers_eq (d:Exp):powers (d 1) (d 0) (d 2)=d:=by
 ext e
 fin_cases e<;>simp

private def cap(A L i:ℕ):=min (A-i) (L-2*i)
private def cell(A L l i q j:ℕ):=
  l+cap A L i-2*q-(j-((A-i)-(L-2*i)))+1

def line(A L l ν ρ r j i q:ℕ):Finset Exp:=
 if ν*(q+j)+ρ*i≤r then (range (cell A L l i q j)).image (powers (i-j) q) else ∅

def block(A L l ν ρ r j i:ℕ):Finset Exp:=
 if j≤ i then (range (cap A L i+1)).biUnion (line A L l ν ρ r j i) else ∅

def sites(A L w l ν ρ r j:ℕ):Finset Exp:=
 (range (w+1)).biUnion (block A L l ν ρ r j)


variable{d:Exp}

private theorem line_mem(hd:d∈line A L l ν ρ r j i q):
  d 0=q∧d 1=i-j∧d 2<cell A L l i q j∧ν*(q+j)+ρ*i≤r:=by
 unfold line at hd
 split_ifs at hd with h
 · obtain⟨n,hn,rfl⟩:=mem_image.mp hd
   simpa only[powers0,powers1,powers2,true_and] using
    (show q=q∧i-j=i-j∧n<cell A L l i q j∧ν*(q+j)+ρ*i≤r from
     ⟨rfl,rfl,mem_range.mp hn,h⟩)
 · simp at hd

private theorem block_mem(hd:d∈block A L l ν ρ r j i):
  d 1+j=i∧d 0≤cap A L i∧d 2<cell A L l i (d 0) j ∧
   ν*(d 0+j)+ρ*i≤r:=by
 unfold block at hd
 split_ifs at hd with h
 · obtain⟨q,hq,hg⟩:=mem_biUnion.mp hd
   obtain⟨h₀,h₁,h₂,h₃⟩:=line_mem hg
   rw[h₀,h₁,Nat.sub_add_cancel h]
   exact⟨rfl,Nat.le_of_lt_succ (mem_range.mp hq),h₂,h₃⟩
 · simp at hd

theorem cardinal(A L w l ν ρ r j:ℕ):
  (sites A L w l ν ρ r j).card=layerSize A L w l ν ρ r j:=by
 unfold sites layerSize
 rw[Finset.card_biUnion]
 · apply sum_congr rfl
   intro i _
   unfold block
   split_ifs with hi
   · rw[Finset.card_biUnion]
     · apply sum_congr rfl
       intro q _
       unfold line
       split_ifs with hq
       · rw[card_image_of_injective _ ?_,card_range]
         · rfl
         · intro a b h
           simpa only[powers2] using congrArg (fun d:Exp=>d 2) h
       · simp
     · intro p _ q _ hpq
       apply disjoint_left.mpr
       intro d h₀ h₁
       exact hpq ((line_mem h₀).1.symm.trans (line_mem h₁).1)
   · simp
 · intro i _ j _ hij
   apply disjoint_left.mpr
   intro d h₀ h₁
   exact hij ((block_mem h₀).1.symm.trans (block_mem h₁).1)


theorem sites_mem_iff(hw:w≤A)(hL:2*w≤L)(hl:A≤l):
  d∈sites A L w l ν ρ r j↔
   (d 0+d 1+j≤A∧d 0+2*(d 1+j)≤L∧d 1+j≤w ∧
    d 2+2*d 0+d 1+2*j≤l+A∧d 2+2*d 0+2*d 1+2*j≤l+L) ∧
   ν*(d 0+j)+ρ*(d 1+j)≤r:=by
 constructor
 · intro h
   obtain⟨i,hi,hd⟩:=mem_biUnion.mp h
   obtain⟨he,hq,hn,hr⟩:=block_mem hd
   subst i
   rw[mem_range] at hi
   unfold cell cap at *
   exact⟨by omega,hr⟩
 · rintro ⟨⟨h₀,h₁,h₂,h₃,h₄⟩,h₅⟩
   refine mem_biUnion.mpr ⟨d 1+j,mem_range.mpr (by omega),?_⟩
   unfold block
   rw[if_pos (by omega:j≤d 1+j)]
   refine mem_biUnion.mpr ⟨d 0,mem_range.mpr (by unfold cap;omega),?_⟩
   unfold line
   rw[if_pos h₅,Nat.add_sub_cancel]
   exact mem_image.mpr ⟨d 2,mem_range.mpr (by unfold cell cap;omega),powers_eq d⟩


def tokens(k:Type)[Field k](s:Finset Exp):Submodule k (Slice k):=
 Submodule.span k (Set.range (fun d:s=>(MvPolynomial.monomial d.val 1:Slice k)))

theorem tokens_iff{s:Finset Exp}{p:Slice k}:p∈tokens k s↔p.support⊆s:=by
 constructor
 · intro hp
   induction hp using Submodule.span_induction with
   | mem p h=>
    obtain⟨d,rfl⟩:=h
    exact MvPolynomial.support_monomial_subset.trans (Finset.singleton_subset_iff.mpr d.prop)
   | zero=>simp
   | add a b _ _ ha hb=>exact MvPolynomial.support_add.trans (union_subset ha hb)
   | smul a b _ hb=>exact MvPolynomial.support_smul.trans hb
 · intro h
   rw[MvPolynomial.as_sum p]
   refine Submodule.sum_mem _ (fun d hd=> ?_)
   have hi:MvPolynomial.monomial d 1∈tokens k s:=
    Submodule.subset_span (Set.mem_range.mpr ⟨⟨d,h hd⟩,rfl⟩)
   have hm:=(tokens k s).smul_mem (p.coeff d) hi
   simpa only[←map_smul,smul_eq_mul,mul_one] using hm

theorem tokens_rank(k:Type)[Field k](s:Finset Exp):
  Module.Finite k (tokens k s)∧finrank k (tokens k s)=s.card:=by
 let b:s→ Slice k:=fun d=>MvPolynomial.monomial d.val 1
 have hi:LinearIndependent k b:=by
  have hh:=(MvPolynomial.basisMonomials (Fin 3) k).linearIndependent.comp
   (fun d:s=>d.val) Subtype.val_injective
  rw[MvPolynomial.coe_basisMonomials] at hh
  exact hh
 change Module.Finite k (Submodule.span k (Set.range b))∧_
 refine⟨Module.Finite.span_of_finite k (Set.finite_range b),?_⟩
 change finrank k (Submodule.span k (Set.range b))=s.card
 rw[finrank_span_eq_card hi,Fintype.card_coe]

end
end Aster71.Jet
end
