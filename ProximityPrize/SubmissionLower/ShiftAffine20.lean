import ProximityPrize.SubmissionLower.ShiftBound20
import Mathlib.Tactic.NormNum
/-! Triangular changes preserving total and vertical degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k E:Type*} [Field k][Field E][Algebra k E]{i j p q t:ℕ}
  {F:MvPolynomial (Fin 5) k}{v:Fin 5→E}
local notation "Π₅" => MvPolynomial (Fin 5) k
local notation "D" => (Fin 5 →₀ ℕ)
def tip(i j t:ℕ):D:=
 Finsupp.single 0 i+Finsupp.single 1 j+Finsupp.single 3 t
@[simp] theorem tip₀ (i j t:ℕ):tip i j t 0=i:=by simp[tip,Finsupp.single_apply]
@[simp] theorem tip₁ (i j t:ℕ):tip i j t 1=j:=by simp[tip,Finsupp.single_apply]
@[simp] theorem tip₂ (i j t:ℕ):tip i j t 2=0:=by simp[tip,Finsupp.single_apply]
@[simp] theorem tip₃ (i j t:ℕ):tip i j t 3=t:=by simp[tip,Finsupp.single_apply]
@[simp] theorem tip₄ (i j t:ℕ):tip i j t 4=0:=by simp[tip,Finsupp.single_apply]
@[simp] theorem tip_eq {i j t a b c:ℕ}:
  tip i j t=tip a b c↔i=a∧j=b∧t=c:=by
 constructor
 · intro h
   exact⟨by simpa using DFunLike.congr_fun h 0,by simpa using DFunLike.congr_fun h 1,
    by simpa using DFunLike.congr_fun h 3⟩
 rintro ⟨rfl,rfl,rfl⟩
 rfl
theorem t5Y(i j t:ℕ)(c:k):
  monomial (tip i j t) c=C c*(X 0^i*X 1^j*X 3^t):=by
 rw[tip,monomial_add_single,monomial_add_single]
 have h:(monomial (Finsupp.single 0 i) c:Π₅)=C c*X 0^i:=by
  simpa using (monomial_add_single (s:=(0:D)) (n:=0) (e:=i) (a:=c))
 rw[h]
 ring
def aI5(a b:k):Π₅ →ₐ[k] Π₅:=
 aeval ![X 0+C b,X 1+C a*(X 0+C b),X 2,X 3,X 4]
def anG(a b:k):Π₅ →ₐ[k] Π₅:=(aI5 (-a) 0).comp (aI5 0 (-b))
def aCr(a b:k)(v:Fin 5→E):Fin 5→E:=
 ![v 0-algebraMap k E b,v 1-algebraMap k E a*v 0,v 2,v 3,v 4]
theorem t5V(a b:k)(Q:Π₅):aI5 a b (anG a b Q)=Q:=by
 have h:(aI5 a b).comp (anG a b)=AlgHom.id k Π₅:=by
  ext i
  fin_cases i<;>simp[anG,aI5]<;>ring
 exact DFunLike.congr_fun h Q
theorem t50(a b:k)(Q:Π₅):anG a b (aI5 a b Q)=Q:=by
 have h:(anG a b).comp (aI5 a b)=AlgHom.id k Π₅:=by
  ext i
  fin_cases i<;>simp[anG,aI5]<;>ring
 exact DFunLike.congr_fun h Q
theorem t5R(a b:k)(Q:Π₅)(v:Fin 5→E):
  aeval (aCr a b v) (aI5 a b Q)=aeval v Q:=by
 have h:(aeval (aCr a b v)).comp (aI5 a b)=aeval v:=by
  ext i
  fin_cases i<;>simp[aCr,aI5]<;>ring
 exact DFunLike.congr_fun h Q
theorem t5P(a b:k)(Q:Π₅)(v:Fin 5→E):
  aeval v (anG a b Q)=aeval (aCr a b v) Q:=by
 rw[←t5R a b (anG a b Q),t5V]
def bin(a b c:k)(r s i j:ℕ):=
 c*(s.choose j:k)*a^(s-j)*((r+(s-j)).choose i:k)*b^(r+(s-j)-i)
theorem tRx(a b c:k)(m:D)(h₂:m 2=0)(h₄:m 4=0):
  aI5 a b (monomial m c) =
   ∑j∈range (m 1+1), ∑i∈range (m 0+(m 1-j)+1),
    monomial (tip i j (m 3)) (bin a b c (m 0) (m 1) i j):=by
 unfold aI5
 rw[t5Q _ _ _ h₂ h₄]
 change C c*((X 0+C b)^(m 0)*(X 1+C a*(X 0+C b))^(m 1)*X 3^(m 3))=_
 rw[add_pow (X 1),mul_sum,sum_mul,mul_sum]
 refine sum_congr rfl fun j _=> ?_
 rw[mul_pow]
 have h:(C c:Π₅)*((X 0+C b)^m 0*(X 1^j*((C a)^(m 1-j)*(X 0+C b)^(m 1-j)) *
   (↑((m 1).choose j):Π₅))*X 3^(m 3)) =
   (X 0+C b)^(m 0+(m 1-j)) *
    (C c*(C a)^(m 1-j)*(↑((m 1).choose j):Π₅)*X 1^j*X 3^(m 3)):=by rw[pow_add];ring
 rw[h,add_pow,sum_mul]
 refine sum_congr rfl fun i _=> ?_
 simp only[bin,t5Y,map_mul,map_pow,map_natCast]
 ring
theorem t5U(a b:k)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0)
  {m:D}(hm:m∈(aI5 a b F).support):
  ∃d∈F.support,m 0+m 1≤d 0+d 1∧m 1≤d 1∧m 2=0∧m 3=d 3∧m 4=0:=by
 rw[F.as_sum,map_sum] at hm
 obtain⟨d,hd,h⟩:=mem_biUnion.mp (support_sum hm)
 have h2:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂.le d hd)
 have h4:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₄.le d hd)
 rw[tRx a b _ d h2 h4] at h
 obtain⟨j,hj,h⟩:=mem_biUnion.mp (support_sum h)
 obtain⟨i,hi,h⟩:=mem_biUnion.mp (support_sum h)
 simp only[mem_range,Nat.lt_succ_iff] at hi hj
 have hji:=Nat.add_le_add_right hi j
 rw[Nat.add_assoc,Nat.sub_add_cancel hj] at hji
 rw[mem_singleton.mp (support_monomial_subset h)]
 refine⟨d,hd,?_⟩
 simp only[tip₀,tip₁,tip₂,tip₃,tip₄]
 exact⟨hji,hj,trivial,trivial,trivial⟩
theorem t5S(a b:k)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  degreeOf 2 (aI5 a b F)=0∧degreeOf 4 (aI5 a b F)=0 ∧
  degreeOf 3 (aI5 a b F)≤degreeOf 3 F:=by
 refine⟨Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),degreeOf_le_iff.mpr ?_⟩
 · intro m hm
   obtain⟨_,_,_,_,he,_⟩:=t5U a b h₂ h₄ hm
   exact he.le
 · intro m hm
   obtain⟨_,_,_,_,_,_,he⟩:=t5U a b h₂ h₄ hm
   exact he.le
 intro m hm
 obtain⟨d,hd,_,_,_,he,_⟩:=t5U a b h₂ h₄ hm
 rw[he]
 exact degreeOf_le_iff.mp le_rfl _ hd
theorem t5Z(a b:k)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  degreeOf 2 (anG a b F)=0∧degreeOf 4 (anG a b F)=0 ∧
  degreeOf 3 (anG a b F)≤degreeOf 3 F:=by
 obtain⟨h₂',h₄',h₃'⟩:=t5S 0 (-b) h₂ h₄
 obtain⟨h₂'',h₄'',h₃''⟩:=t5S (-a) 0 h₂' h₄'
 exact⟨h₂'',h₄'',h₃''.trans h₃'⟩
theorem t5T(a b:k)(h₂:degreeOf 2 F=0)(h₄:degreeOf 4 F=0):
  degreeOf 3 (aI5 a b F)=degreeOf 3 F:=by
 obtain⟨h₂',h₄',h₃'⟩:=t5S a b h₂ h₄
 have h:=(t5Z a b h₂' h₄').2.2
 rw[t50] at h
 exact le_antisymm h₃' h
theorem t5W(a b:k)(h:law F v):law (aI5 a b F) (aCr a b v):=by
 intro Q h₂ h₄ he
 obtain⟨h₂',h₄',_⟩:=t5Z a b h₂ h₄
 have hd:=h _ h₂' h₄' ((t5P a b Q v).trans he)
 simpa only[t5V] using map_dvd (aI5 a b) hd
theorem t5X(a b:k)(h:plane F v):plane (aI5 a b F) (aCr a b v):=by
 intro Q h₂ h₄ h₃ he
 obtain⟨h₂',h₄',h₃'⟩:=t5Z a b h₂ h₄
 have hd:=h _ h₂' h₄' (Nat.eq_zero_of_le_zero (h₃'.trans h₃.le)) ((t5P a b Q v).trans he)
 simpa only[t5V] using map_dvd (aI5 a b) hd
end ahk.Shift
