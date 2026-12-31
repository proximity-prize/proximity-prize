import ProximityPrize.SubmissionLower.QuadRead
import ProximityPrize.SubmissionLower.QuadCoeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadPush
import ProximityPrize.SubmissionLower.QuadRayRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial
variable{Φ:Type} [Field Φ]
variable{U V P Q R f:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}
set_option maxHeartbeats 2400000
def wr(p q r:Polynomial Φ):Polynomial Φ:=
 r*(derivative p*derivative (derivative q)-derivative q*derivative (derivative p)) -
 q*(derivative p*derivative (derivative r)-derivative r*derivative (derivative p)) +
 p*(derivative q*derivative (derivative r)-derivative r*derivative (derivative q))

private theorem wr_expand(A B C₀:Polynomial Φ)
  (a b c d e u g i j:Φ):
  wr (C a*A+C b*B+C c*C₀) (C d*A+C e*B+C u*C₀) (C g*A+C i*B+C j*C₀) =
   C (a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e))*wr A B C₀:=by
 simp only[wr,derivative_add,derivative_C_mul,map_mul,map_sub,map_add]
 ring

private theorem det_zero{A B C₀:Polynomial Φ}{a b c d e u g i j:Φ}
  (hc:∀t,A.coeff t∈F)(ha:A≠0)
  (hm:f.Monic)(ht:¬ ∀t,IsAlgebraic F (f.coeff t))
  (hp:f∣C a*A+C b*B+C c*C₀)
  (hq:f∣C d*A+C e*B+C u*C₀)
  (hr:f∣C g*A+C i*B+C j*C₀):
  a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e)=0:=by
 by_contra h
 let m:=a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e)
 have he:f∣C m*A:=by
  have hh:=dvd_add (dvd_sub (dvd_mul_of_dvd_right hp (C (e*j-u*i)))
   (dvd_mul_of_dvd_right hq (C (b*j-c*i)))) (dvd_mul_of_dvd_right hr (C (b*u-c*e)))
  convert hh using 1
  simp only[m,map_mul,map_sub,map_add]
  ring
 have hA:f∣A:=by
  have hh:=dvd_mul_of_dvd_right he (C m⁻¹)
  rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ h,map_one,one_mul] at hh
 exact ht (coeff_algebraic ha hA hm hc)

theorem flat_rows(hU:QuietRow F δ U)(hV:QuietRow F δ V)(hm:f.Monic)
  (ht:¬ ∀t,IsAlgebraic F (f.coeff t))
  (hP:Pencil U V P)(hQ:Pencil U V Q)(hR:Pencil U V R)
  (hp:f∣P)(hq:f∣Q)(hr:f∣R):wr P Q R=0:=by
 obtain⟨a,b,c,rfl⟩:=hP
 obtain⟨d,e,u,rfl⟩:=hQ
 obtain⟨g,i,j,rfl⟩:=hR
 simp only[mul_assoc (C b),mul_assoc (C e),mul_assoc (C i)] at hp hq hr ⊢
 rw[wr_expand]
 by_cases h:U=0
 · simp[h,wr]
 have he:=det_zero (A:=U^2) (fun t=>by rw[sq];exact(hU.mul hU t).1)
  (pow_ne_zero 2 h) hm ht hp hq hr
 rw[he,map_zero,zero_mul]

end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
section
open MvPolynomial Aster71.Plane.Quad
variable{k Φ:Type} [Field k][Field Φ]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
def det3(P Q R:Six k):Six k:=
 R*rowMinor P Q-Q*rowMinor P R+P*rowMinor Q R

def fstDet(P Q:Form k):Six k:=
 det3 (baseRow P Q) (D (baseRow P Q)) (axes Q)

def sndDet(P Q:Form k):Six k:=
 det3 (baseRow P Q) (D (baseRow P Q)) (D (D (baseRow P Q)))

theorem D_add(A B:Six k):D (A+B)=D A+D B:=by
 simp only[D,map_add]
 ring

theorem D_sub(A B:Six k):D (A-B)=D A-D B:=by
 simp only[D,map_sub]
 ring

theorem D_mul(A B:Six k):D (A*B)=A*D B+B*D A:=by
 simp only[D,pderiv_mul]
 ring

theorem wr_linear(P Q R S:Polynomial Φ)(a:Φ):
  wr P Q (R+Polynomial.C a*S)=wr P Q R+Polynomial.C a*wr P Q S:=by
 simp only[wr,Polynomial.derivative_add,Polynomial.derivative_C_mul]
 ring

theorem wr_read{ψ:Six k →+* Polynomial Φ}
  (hψ:∀T,ψ (pderiv 3 T)=Polynomial.derivative (ψ T))
  (P Q R:Six k):ψ (det3 P Q R)=wr (ψ P) (ψ Q) (ψ R):=by
 simp only[wr,det3,rowMinor,map_sub,map_add,map_mul,hψ]

theorem psi_partial{ψ:Six k →+* Polynomial Φ}
  (hc:∀a,Polynomial.derivative (ψ (C a))=0)
  (hx:∀i,ψ (pderiv 3 (X i))=Polynomial.derivative (ψ (X i)))(T:Six k):
  ψ (pderiv 3 T)=Polynomial.derivative (ψ T):=by
 induction T using MvPolynomial.induction_on with
 | C a=>rw[pderiv_C,map_zero,hc]
 | add A B ha hb=>rw[map_add,map_add,map_add,Polynomial.derivative_add,ha,hb]
 | mul_X A i ha=>simp only[pderiv_mul,map_mul,map_add,ha,hx,Polynomial.derivative_mul]

theorem psi_der{ψ:Six k →+* Polynomial Φ}
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (s:Φ)(hc:∀a,T (ψ (C a))=0)
  (hx:∀i,T (ψ (X i))=ψ (D (X i))+Polynomial.C s*ψ (pderiv 5 (X i)))(P:Six k):
  T (ψ P)=ψ (D P)+Polynomial.C s*ψ (pderiv 5 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[hc,D,pderiv_C]
 | add P Q hp hq=>rw[D_add,map_add,map_add,map_add,map_add,map_add,hp,hq];ring
 | mul_X P i h=>
  rw[D_mul,pderiv_mul,map_mul,T.leibniz,smul_eq_mul,smul_eq_mul,h,hx]
  simp only[map_mul,map_add]
  ring


theorem axes_extra(P:Form k):
  pderiv 4 (axes P)=0∧pderiv 5 (axes P)=0:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[axes]
 | add p q hp hq=>
  simp only[axes,map_add] at *
  simp[hp,hq]
 | mul_X p i hp=>
  unfold axes at *
  rw[map_mul,rename_X]
  fin_cases i<;>simp[pderiv_mul,hp,pderiv_X,Pi.single_apply]

theorem dr5(P:Six k):pderiv 5 (D P)=D (pderiv 5 P)+pderiv 4 P:=by
 simp only[D,map_add,pderiv_mul]
 rw[pderiv_comm 5 0 P,pderiv_comm 5 1 P,pderiv_comm 5 2 P,pderiv_comm 5 4 P]
 simp[pderiv_X,Pi.single_apply]
<;>ring


theorem base5(P Q:Form k):pderiv 5 (baseRow P Q)=0:=by
 simp[baseRow,pderiv_mul,(axes_extra P).2,(axes_extra Q).2,pderiv_X,Pi.single_apply]

theorem base4(P Q:Form k):pderiv 4 (baseRow P Q)=axes Q:=by
 simp[baseRow,pderiv_mul,(axes_extra P).1,(axes_extra Q).1,pderiv_X,Pi.single_apply]

theorem D_zero:D (0:Six k)=0:=by simp[D]

theorem redirect{ψ:Six k →+* Polynomial Φ}
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))(s:Φ)
  (hψ:∀R,ψ (pderiv 3 R)=Polynomial.derivative (ψ R))
  (hδ:∀R,T (ψ R)=ψ (D R)+Polynomial.C s*ψ (pderiv 5 R))
  (P Q:Form k)
  (h:wr (ψ (baseRow P Q)) (T (ψ (baseRow P Q))) (T (T (ψ (baseRow P Q))))=0):
  ψ (sndDet P Q)+Polynomial.C s*ψ (fstDet P Q)=0:=by
 have h₁:T (ψ (baseRow P Q))=ψ (D (baseRow P Q)):=by
  rw[hδ,base5,map_zero,mul_zero,add_zero]
 rw[h₁,hδ,dr5,base5,D_zero,zero_add,base4,wr_linear] at h
 rw[sndDet,fstDet,wr_read hψ,wr_read hψ]
 exact h

end
section
open MvPolynomial
variable{k:Type} [Field k]
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6400
def freeze(a b:k):Six k →+* Form k:=
 eval₂Hom C ![X 0,X 1,X 2,X 3,C a,C b]

theorem freeze_part(a b:k)(j:Fin 4)(F:Six k):
  freeze a b (pderiv j.castSucc.castSucc F)=pderiv j (freeze a b F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[freeze]
 | add F G hF hG=>simp only[map_add,hF,hG]
 | mul_X F i hF=>
  have hx:freeze a b (pderiv j.castSucc.castSucc (X i))=pderiv j (freeze a b (X i)):=by
   rw[freeze,eval₂Hom_X']
   fin_cases j<;>fin_cases i<;>simp[pderiv_X,Pi.single_apply]
  simp only[pderiv_mul,map_add,map_mul,hF,hx]

theorem freeze_axes(a b:k)(P:Form k):freeze a b (axes P)=P:=by
 unfold axes
 induction P using MvPolynomial.induction_on with
 | C c=>simp[freeze]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p i h=>
  rw[map_mul,map_mul,h,rename_X,freeze,eval₂Hom_X']
  fin_cases i<;>rfl

theorem see_eq(β y v z a b:k)(F:Six k):
  see β y v z a b F=eval ![β,y,v,z] (freeze a b F):=by
 suffices see β y v z a b=(eval ![β,y,v,z]).comp (freeze a b) from DFunLike.congr_fun this F
 ext i
 · simp[see,freeze]
 · fin_cases i<;>simp[see,freeze]

theorem freeze_D(a b:k)(F:Six k):
  freeze a b (D F)=drift a (freeze a b F)+C b*freeze a b (pderiv 4 F):=by
 unfold D drift
 simp only[map_add,map_mul]
 rw[←freeze_part a b 0,←freeze_part a b 1,←freeze_part a b 2]
 congr 1
 · simp[freeze]
 · simp[freeze]

theorem freeze_Q(a b:k)(Q:Form k):
  freeze a b (D (axes Q))=drift a Q:=by
 rw[freeze_D,freeze_axes,(axes_extra Q).1,map_zero,mul_zero,add_zero]

theorem dr4(F:Six k):pderiv 4 (D F)=D (pderiv 4 F)+pderiv 2 F:=by
 simp only[D,map_add,pderiv_mul]
 rw[pderiv_comm 4 0 F,pderiv_comm 4 1 F,pderiv_comm 4 2 F]
 simp[pderiv_X,Pi.single_apply]
<;>ring

theorem freeze_row(P Q:Form k)(a b:k):freeze a b (baseRow P Q)=basic P Q a:=by
 rw[baseRow,map_sub,map_mul,freeze_axes,freeze_axes]
 simp[basic,freeze]

theorem freeze_step(P Q:Form k)(a b:k):
  freeze a b (D (baseRow P Q))=step P Q a b:=by
 rw[freeze_D,base4,freeze_axes,freeze_row,step]

theorem freeze_quad(P Q:Form k)(a b:k)(h:degreeOf 2 Q=0):
  freeze a b (D (D (baseRow P Q)))=quad P Q a b:=by
 have h₀:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 rw[freeze_D,dr4,base4,map_add,freeze_Q,freeze_step]
 rw[show(2:Fin 6)=(2:Fin 4).castSucc.castSucc from rfl,freeze_part,freeze_row]
 simp only[step,drift,basic,quad,map_add,map_sub,pderiv_mul,h₀,pderiv_C]
 ring

theorem freeze_cube(P Q:Form k)(a b:k)(h:degreeOf 2 Q=0):
  freeze a b (D (D (D (baseRow P Q))))=cube P Q a b:=by
 have h₀:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 rw[freeze_D,dr4,freeze_quad _ _ _ _ h,map_add,freeze_D,dr4,base4,map_add,freeze_Q]
 have ha (F:Six k):freeze a b (pderiv 2 F)=pderiv 2 (freeze a b F):=freeze_part a b 2 F
 rw[ha,freeze_row,ha,freeze_step,map_add,dr4,(axes_extra Q).1,D_zero,
   zero_add,map_add,ha,freeze_axes,h₀,pderiv_comm 4 2,base4,ha,freeze_axes,h₀]
 simp only[cube,step,basic,pderiv_mul,pderiv_C,map_add,map_zero,map_neg,map_sub,h₀,zero_mul,
  mul_zero,add_zero,zero_add,zero_sub,sub_eq_add_neg]
<;>ring

theorem ScalarGood.good{P Q:Form k}(h:degreeOf 2 Q=0)
  {β y v z:k}(hg:ScalarGood P Q β y v z):
  Good P Q β y v z:=by
 simp only[Good,see_eq,freeze_row,freeze_step,freeze_quad _ _ _ _ h,freeze_axes,freeze_Q,
  rowMinor,map_sub,map_mul,freeze_cube _ _ _ _ h]
 have hs (a b:k) (G:Six k):freeze a b (pderiv 3 G)=pderiv 3 (freeze a b G):=
  freeze_part _ _ 3 _
 simpa only[ScalarGood,hs,freeze_row,freeze_step] using hg

theorem ScalarRegular.regular{P Q:Form k}(h:degreeOf 2 Q=0)
  {β:k}(hg:ScalarRegular P Q β):Regular P Q β:=by
 intro A ha
 obtain⟨y,v,z,hn,hg⟩:=hg A ha
 exact⟨y,v,z,hn,hg.good h⟩
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
theorem part_low(P:Six k)(i j:Fin 6):
  degreeOf i (pderiv j P)≤degreeOf i P-(if i=j then 1 else 0):=by
 rw[degreeOf_eq_sup]
 refine Finset.sup_le fun t ht=> ?_
 have ht':t+Finsupp.single j 1∈P.support:=by
  rw[mem_support_iff,coeff_pderiv] at ht
  exact mem_support_iff.mpr (left_ne_zero_of_mul ht)
 have h:=le_degreeOf_of_mem_support i ht'
 rw[Finsupp.add_apply,Finsupp.single_apply] at h
 split_ifs at h ⊢<;>omega

theorem part_le(P:Six k)(i j:Fin 6):
  degreeOf i (pderiv j P)≤degreeOf i P:=
 (part_low P i j).trans (Nat.sub_le ..)

theorem leaf_zero{i:Fin 6}{P:Six k}(h:degreeOf i P≤0):pderiv i P=0:=
 pderiv_eq_zero_of_notMem_vars (fun hi=>mem_vars_iff_degreeOf_ne_zero.mp hi
  (Nat.eq_zero_of_le_zero h))

theorem grade_axes(P:Form k):degreeOf 5 (axes P)≤0∧degreeOf 4 (axes P)≤0:=by
 unfold axes
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add P Q hp hq=>
  rw[map_add]
  exact⟨(degreeOf_add_le ..).trans (max_le hp.1 hq.1),
   (degreeOf_add_le ..).trans (max_le hp.2 hq.2)⟩
 | mul_X P i hp=>
  rw[map_mul,rename_X]
  constructor<;>refine(degreeOf_mul_le ..).trans ?_
  · fin_cases i<;>simp[degreeOf_X]<;>exact Nat.eq_zero_of_le_zero hp.1
  · fin_cases i<;>simp[degreeOf_X]<;>exact Nat.eq_zero_of_le_zero hp.2

theorem grade_row(P Q:Form k):degreeOf 5 (baseRow P Q)≤0:=by
 apply(degreeOf_sub_le ..).trans
 apply max_le _ (grade_axes P).1
 apply(degreeOf_mul_le ..).trans
 simpa[degreeOf_X] using (grade_axes Q).1

theorem grade_D(F:Six k){n:ℕ}(h:degreeOf 5 F≤n)
  (hp:degreeOf 5 (pderiv 4 F)+1≤n):degreeOf 5 (D F)≤n:=by
 have hx (i j:Fin 6) (hi:i≠5):degreeOf 5 (X i*pderiv j F)≤n:=by
  apply(degreeOf_mul_le ..).trans
  rw[degreeOf_X_of_ne hi.symm,zero_add]
  exact(part_le ..).trans h
 unfold D
 refine(degreeOf_add_le ..).trans (max_le
  ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans h) (hx _ _ (by decide))))
    (hx _ _ (by decide)))) ?_)
 exact(degreeOf_mul_le ..).trans (by rw[degreeOf_X_self,add_comm];exact hp)

theorem grade_pair(P Q:Form k):
  degreeOf 5 (D (baseRow P Q))≤1∧degreeOf 5 (D (D (baseRow P Q)))≤1:=by
 have h₀:=grade_row P Q
 have h₁:=grade_D (baseRow P Q) (n:=1) (by omega)
  (by rw[base4];exact Nat.add_le_add_right (grade_axes Q).1 1)
 refine⟨h₁,grade_D _ h₁ ?_⟩
 rw[dr4,base4]
 have ha:degreeOf 5 (D (axes Q))≤0:=by
  unfold D
  rw[(axes_extra Q).1,mul_zero,add_zero]
  refine(degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans (grade_axes Q).1) ?_)) ?_)
  all_goals
   refine(degreeOf_mul_le ..).trans ?_
   rw[degreeOf_X_of_ne (by decide),zero_add]
   exact(part_le ..).trans (grade_axes Q).1
 exact Nat.add_le_add_right ((degreeOf_add_le ..).trans
  (max_le ha ((part_le ..).trans h₀))) 1


theorem grade_minor(F G:Six k):
  degreeOf 5 (rowMinor F G)≤degreeOf 5 F+degreeOf 5 G:=by
 unfold rowMinor
 refine(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans (Nat.add_le_add (part_le ..) ((part_le ..).trans (part_le ..)))) ?_)
 rw[add_comm]
 exact(degreeOf_mul_le ..).trans (Nat.add_le_add (part_le ..) ((part_le ..).trans (part_le ..)))

theorem grade_det(F G H:Six k):
  degreeOf 5 (det3 F G H)≤degreeOf 5 F+degreeOf 5 G+degreeOf 5 H:=by
 unfold det3
 refine(degreeOf_add_le ..).trans (max_le
  ((degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))) ((degreeOf_mul_le ..).trans ?_))
 all_goals
  refine(Nat.add_le_add_left (grade_minor ..) _).trans ?_
  omega

theorem grade_second(P Q:Form k):degreeOf 5 (sndDet P Q)≤2:=by
 obtain⟨h,h'⟩:=grade_pair P Q
 exact(grade_det ..).trans (Nat.add_le_add (Nat.add_le_add (grade_row P Q) h) h')

theorem grade_first(P Q:Form k):degreeOf 5 (fstDet P Q)≤0:=by
 let F:=baseRow P Q
 let G:=pderiv 0 F+X 2*pderiv 1 F+X 4*pderiv 2 F
 have hF:=grade_row P Q
 have hG:degreeOf 5 G≤0:=by
  refine(degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans hF) ?_)) ?_)
  all_goals
   refine(degreeOf_mul_le ..).trans ?_
   rw[degreeOf_X_of_ne (by decide),zero_add]
   exact(part_le ..).trans hF
 have eq:D F=G+X 5*axes Q:=by unfold D G F;rw[base4]
 have hdet:fstDet P Q=det3 F G (axes Q):=by
  change det3 F (D F) (axes Q)=_
  rw[eq]
  simp only[det3,rowMinor,pderiv_mul,map_add,pderiv_X_of_ne (show(5:Fin 6)≠3 by decide),
   zero_mul,zero_add]
  ring
 rw[hdet]
 exact(grade_det ..).trans (Nat.add_le_add (Nat.add_le_add hF hG) (grade_axes Q).1)

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
theorem triple_zero(P:Six k)(h:degreeOf 5 P≤2):
  pderiv 5 (pderiv 5 (pderiv 5 P))=0:=by
 apply leaf_zero
 have h₁:=part_low P 5 5
 have h₂:=part_low (pderiv 5 P) 5 5
 have h₃:=part_low (pderiv 5 (pderiv 5 P)) 5 5
 simp only[if_true] at h₁ h₂ h₃
 omega

theorem drop_last[CharP k 2130706433](P:Six k)(h:degreeOf 5 P≤3)
  (hz:pderiv 5 (pderiv 5 (pderiv 5 P))=0):degreeOf 5 P≤2:=by
 rw[degreeOf_eq_sup]
 refine Finset.sup_le fun t ht=> ?_
 by_contra! hu
 have he:=(le_degreeOf_of_mem_support 5 ht).trans h
 have ht₃:t 5=3:=by omega
 let a:=Finsupp.single (5:Fin 6) (1:ℕ)
 let x:=t-Finsupp.single (5:Fin 6) 3
 have h₀:x 5=0:=by simp[x,Finsupp.tsub_apply,ht₃]
 have h₁:a 5=1:=Finsupp.single_eq_same
 have h₂:x+a+a+a=t:=by
  rw[add_assoc,add_assoc,←add_assoc a]
  have ha:a+a+a=Finsupp.single 5 3:=by
   rw[show a=Finsupp.single 5 1 from rfl,←Finsupp.single_add,←Finsupp.single_add]
  rw[ha]
  exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ht₃.ge)
 have hf:=congrArg (fun S:Six k=>S.coeff x) hz
 rw[coeff_pderiv,coeff_pderiv,coeff_pderiv,show(0:Six k).coeff x=0 from by simp] at hf
 have hne (j:ℕ) (hj:j≤2):(j:k)+1≠0:=by
  rw[←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff k 2130706433]
  exact fun hh=>(show j+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) hh)
 rw[show Finsupp.single (5:Fin 6) 1=a from rfl,h₂] at hf
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mem_support_iff.mp ht)
  (hne _ (by simp only[Finsupp.add_apply,h₀,h₁];decide)))
  (hne _ (by simp only[Finsupp.add_apply,h₀,h₁];decide)))
  (hne _ (by omega)) hf

def cancel(H B:Six k):=pderiv 5 H*B-H*pderiv 5 B

theorem cancel_deg[CharP k 2130706433](H B:Six k)(hh:degreeOf 5 H≤2)
  (hb:degreeOf 5 B≤2):degreeOf 5 (cancel H B)≤2:=by
 apply drop_last
 · have hh':=part_low H 5 5
   have hb':=part_low B 5 5
   simp only[if_true] at hh' hb'
   exact(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans (by omega))
    ((degreeOf_mul_le ..).trans (by omega)))
 simp only[cancel,pderiv_mul,map_sub,map_add,triple_zero _ hh,triple_zero _ hb,map_zero]
 ring

def defect(P Q:Form k)(H:Six k):=
 cancel H (sndDet P Q)-fstDet P Q*D H

theorem defect_degree[CharP k 2130706433](P Q:Form k)(H:Six k)
  (hh:degreeOf 5 H≤2)(ht:degreeOf 5 (pderiv 4 H)≤1):
  degreeOf 5 (defect P Q H)≤2:=
 (degreeOf_sub_le ..).trans (max_le (cancel_deg _ _ hh (grade_second P Q))
  ((degreeOf_mul_le ..).trans (Nat.add_le_add (grade_first P Q) (grade_D H hh (by omega)))))

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
section
abbrev Surface2(k:Type) [Field k]:=MvPolynomial (Fin 2) k

def plane(β y v z:k):Six k →+* Surface2 k:=
 eval₂Hom C ![C β,C y,C v,C z,X 0,X 1]

def pin(z:k):Six k →+* Six k:=
 eval₂Hom C ![X 0,X 1,X 2,C z,X 4,X 5]

theorem plane_see(β y v z a b:k)(P:Six k):
  eval ![a,b] (plane β y v z P)=see β y v z a b P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane,see]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,map_mul,map_mul,h]
  fin_cases i<;>simp[plane,see]

theorem plane_pin(β y v z:k)(P:Six k):
  plane β y v z (pin z P)=plane β y v z P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[pin]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,map_mul,map_mul,h]
  fin_cases i<;>simp[plane,pin]

theorem pin_D(z:k)(P:Six k):D (pin z P)=pin z (D P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[pin,D]
 | add P Q hp hq=>rw[map_add,D_add,D_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,D_mul,D_mul,map_add,map_mul,map_mul,h]
  fin_cases i<;>simp[pin,D,pderiv_X,Pi.single_apply]

theorem plane4(β y v z:k)(P:Six k):
  plane β y v z (pderiv 4 P)=pderiv 0 (plane β y v z P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  simp only[pderiv_mul,map_add,map_mul,h]
  fin_cases i<;>simp[plane,pderiv_X,Pi.single_apply]

theorem plane5(β y v z:k)(P:Six k):
  plane β y v z (pderiv 5 P)=pderiv 1 (plane β y v z P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  simp only[pderiv_mul,map_add,map_mul,h]
  fin_cases i<;>simp[plane,pderiv_X,Pi.single_apply]


theorem grade_image{n m:ℕ}(j:Fin n)(i:Fin m)
  (φ:MvPolynomial (Fin n) k →+* MvPolynomial (Fin m) k)
  (hc:∀t,degreeOf i (φ (C t))≤0)
  (hx:∀a,degreeOf i (φ (X a))≤ if j=a then 1 else 0)
  (P:MvPolynomial (Fin n) k):degreeOf i (φ P)≤degreeOf j P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun t ht=> ?_)
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(degreeOf_mul_le ..).trans ?_
 rw[Nat.eq_zero_of_le_zero (hc _),zero_add]
 refine(degreeOf_prod_le ..).trans ?_
 refine(Finset.sum_le_sum (g:=fun a=>if j=a then t a else 0) ?_).trans ?_
 · intro a ha
   rw[map_pow]
   apply(degreeOf_pow_le ..).trans
   have h:=hx a
   split_ifs at h ⊢
   · simpa using Nat.mul_le_mul_left (t a) h
   · simp[Nat.eq_zero_of_le_zero h]
 rw[Finset.sum_ite_eq]
 split
 · exact le_degreeOf_of_mem_support _ ht
 · exact Nat.zero_le _

theorem grade_pin(z:k)(P:Six k):degreeOf 5 (pin z P)≤degreeOf 5 P:=
 grade_image _ _ _ (fun t=>by simp[pin]) (fun i=>by
  fin_cases i<;>simp[pin,degreeOf_X]) P

theorem grade_plane(β y v z:k)(P:Six k):
  degreeOf 1 (plane β y v z P)≤degreeOf 5 P:=
 grade_image _ _ _ (fun t=>by simp[plane]) (fun i=>by
  fin_cases i<;>simp[plane,degreeOf_X]) P

theorem surface_ext[Infinite k](F G:Surface2 k)
  (h:∀a b,eval ![a,b] F=eval ![a,b] G):F=G:=by
 apply MvPolynomial.funext
 intro x
 have he: ![x 0,x 1]=x:=by funext i;fin_cases i<;>rfl
 simpa only[he] using h (x 0) (x 1)

end
section
theorem unbalanced{F G H M N U L:Surface2 k}(hn:F≠0)(hp:U≠0)
  (hf:degreeOf 0 F≤3)(hg:degreeOf 0 G≤2)(hh:degreeOf 0 H≤0)
  (hm:degreeOf 0 M=4)(hm':degreeOf 0 N≤2)(hu:degreeOf 0 U≤0)
  (h₀:G*M=F*(N+L))(h₁:H*M=F*U+G*L)(h₂:H*N=G*U+H*L):False:=by
 have ht:H≠0:=by
  intro hz
  rw[hz,zero_mul,zero_mul,add_zero] at h₂
  have hz':=(mul_eq_zero.mp h₂.symm).resolve_right hp
  rw[hz,hz',zero_mul,zero_mul,add_zero] at h₁
  exact mul_ne_zero hn hp h₁.symm
 have hl:degreeOf 0 L≤2:=by
  by_cases hL:L=0
  · simp[hL]
  have he:degreeOf 0 (H*L)≤2:=by
   rw[eq_sub_of_add_eq' h₂.symm]
   exact(degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
  rw[degreeOf_mul_eq ht hL] at he
  omega
 have hz:M≠0:=fun e=>by simp[e] at hm
 have hg':degreeOf 0 G≤1:=by
  by_cases hG:G=0
  · simp[hG]
  have he:degreeOf 0 (G*M)≤5:=by
   rw[h₀]
   refine(degreeOf_mul_le ..).trans ?_
   have hw:degreeOf 0 (N+L)≤2:=(degreeOf_add_le ..).trans (max_le hm' hl)
   omega
  rw[degreeOf_mul_eq hG hz] at he
  omega
 have he:degreeOf 0 (H*M)≤3:=by
  rw[h₁]
  exact(degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
 rw[degreeOf_mul_eq ht hz] at he
 omega

def hook(a b c d:k):Surface2 k:=
 C a*X 1+C b*X 0^2+C c*X 0+C d

theorem hook_degree{a b c d:k}(hb:b≠0):
  degreeOf 0 (hook a b c d)=2:=by
 have h₁:degreeOf 0 (C a*X 1:Surface2 k)≤0:=
  (degreeOf_mul_le ..).trans (by simp[degreeOf_X])
 have h₂:degreeOf 0 (C b*X 0^2:Surface2 k)=2:=by
  rw[degreeOf_mul_eq (C_ne_zero.mpr hb) (pow_ne_zero 2 (X_ne_zero _))]
  simp
 have h₃:degreeOf 0 (C c*X 0:Surface2 k)≤1:=
  (degreeOf_mul_le ..).trans (by simp)
 have h₄:degreeOf 0 (C b*X 0^2+C a*X 1:Surface2 k)=2:=by
  rw[degreeOf_add_eq_of_degreeOf_lt (by omega),h₂]
 have h₅:degreeOf 0 (C b*X 0^2+C a*X 1+C c*X 0:Surface2 k)=2:=by
  rw[degreeOf_add_eq_of_degreeOf_lt (by omega),h₄]
 rw[hook,add_comm (C a*X 1),degreeOf_add_eq_of_degreeOf_lt (by simp[h₅]),h₅]

theorem hook_d(a b c d:k):pderiv 1 (hook a b c d)=C a:=by
 simp[hook,pderiv_mul,pderiv_X,Pi.single_apply,pow_two]


theorem cannot_balance[CharP k 2130706433]{F L:Surface2 k}
  (hn:F≠0)(h₀:degreeOf 0 F≤3)(h₁:degreeOf 0 (pderiv 1 F)≤2)
  (h₂:degreeOf 0 (pderiv 1 (pderiv 1 F))≤0)
  (h₃:pderiv 1 (pderiv 1 (pderiv 1 F))=0)(hl:pderiv 1 L=0)
  {a b c d e f g h:k}(ha:a≠0)(hb:b≠0)(he:e≠0)(hf:f≠0)
  (hw:pderiv 1 F*(hook a b c d*hook e f g h)
     - F*pderiv 1 (hook a b c d*hook e f g h)=F*L):False:=by
 let M:=hook a b c d*hook e f g h
 have hd:degreeOf 0 M=4:=by
  have hu:=hook_degree (a:=a) (c:=c) (d:=d) hb
  have hv:=hook_degree (a:=e) (c:=g) (d:=h) hf
  rw[show M= _*_ from rfl,degreeOf_mul_eq (fun hh=>by simp[hh] at hu)
   (fun hh=>by simp[hh] at hv),hu,hv]
 have hd':degreeOf 0 (pderiv 1 M)≤2:=by
  simp only[M,pderiv_mul,hook_d]
  exact(degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans (by simp[hook_degree hb,hook_degree hf]))
   ((degreeOf_mul_le ..).trans (by simp[hook_degree hb,hook_degree hf])))
 have hu:pderiv 1 (pderiv 1 M)=C (2*a*e):=by
  simp only[M,pderiv_mul,hook_d,map_add,pderiv_C,map_ofNat,map_mul]
  ring
 have ht:(2:k)≠0:=by
  change ((2:ℕ):k)≠0
  rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
  decide
 have hh:pderiv 1 (pderiv 1 F)*M=F*pderiv 1 (pderiv 1 M)+pderiv 1 F*L:=by
  change pderiv 1 F*M-F*pderiv 1 M=F*L at hw
  have hv:=congrArg (pderiv 1) hw
  simp only[map_sub,pderiv_mul,hl] at hv
  linear_combination hv
 refine unbalanced (G:=pderiv 1 F) (H:=pderiv 1 (pderiv 1 F)) (M:=M)
  (N:=pderiv 1 M) (U:=pderiv 1 (pderiv 1 M)) (L:=L) hn
  (by rw[hu];exact C_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht ha) he))
  h₀ h₁ h₂ hd hd' (by rw[hu,degreeOf_C]) ?_ hh ?_
 · change pderiv 1 F*M-F*pderiv 1 M=F*L at hw
   linear_combination hw
 · have hv:=congrArg (pderiv 1) hh
   simp only[map_add,pderiv_mul,hl,h₃,hu,pderiv_C] at hv
   rw[hu]
   linear_combination hv

end
end
end
end Aster71.Plane.QuadTaylor.Rank
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
variable{k:Type} [Field k]
variable{β y v z:k}{P Q:Form k}{H:Six k}
theorem Good.reduced[Infinite k](h:Good P Q β y v z):
  let ε:=plane β y v z
  ε (fstDet P Q)=0∧ε (D (fstDet P Q))=0∧ε (sndDet P Q)=0 ∧
  ∃u u₂ u₁ u₀ w w₂ w₁ w₀:k,u≠0∧u₂≠0∧w≠0∧w₂≠0 ∧
   ε (D (sndDet P Q))=hook u u₂ u₁ u₀*hook w w₂ w₁ w₀:=by
 obtain⟨hs,u,u₂,u₁,u₀,w,w₂,w₁,w₀,hu,hu',hw,hw',he⟩:=h
 refine⟨?_,?_,?_,u,u₂,u₁,u₀,w,w₂,w₁,w₀,hu,hu',hw,hw',?_⟩
 all_goals
  apply surface_ext
  intro a b
  rw[plane_see]
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=hs a b
  simp only[fstDet,sndDet,det3,D_add,D_sub,D_mul,map_add,map_sub,map_mul,h₀,h₁,h₂,h₃,h₄,
   map_zero,mul_zero,zero_mul,add_zero,sub_zero]
 rw[zero_add,mul_comm]
 simpa only[hook,map_mul,map_add,map_pow,eval_X,eval_C,Matrix.cons_val_zero,
  Matrix.cons_val_one] using he a b

theorem pin_quotient[CharP k 2130706433](hh:degreeOf 5 H=2)
  (ht:degreeOf 5 (pderiv 4 H)≤1)(h:H∣pin z (defect P Q H)):
  ∃K,pin z (defect P Q H)=H*K∧pderiv 5 K=0:=by
 obtain⟨K,hK⟩:=h
 refine⟨K,hK,?_⟩
 have hn:H≠0:=fun he=>by simp[he] at hh
 by_cases hk:K=0
 · rw[hk,map_zero]
 have hg:=(grade_pin z _).trans (defect_degree P Q H hh.le ht)
 rw[hK,degreeOf_mul_eq hn hk,hh] at hg
 exact leaf_zero (by omega)


theorem Good.reject[Infinite k][CharP k 2130706433](h:Good P Q β y v z)
  (hh:degreeOf 5 H=2)(ht:degreeOf 5 (pderiv 4 H)≤1)
  (hdiv:H∣pin z (defect P Q H))
  (hn:plane β y v z H≠0)
  (h₀:degreeOf 0 (plane β y v z H)≤3)
  (h₁:degreeOf 0 (pderiv 1 (plane β y v z H))≤2)
  (h₂:degreeOf 0 (pderiv 1 (pderiv 1 (plane β y v z H)))≤0):False:=by
 obtain⟨ha,hd,hb,a,b,c,d,e,f,g,i,hu,hv,hw,hx,hm⟩:=h.reduced
 obtain⟨K,hK,hk⟩:=pin_quotient hh ht hdiv
 have h₃:pderiv 1 (pderiv 1 (pderiv 1 (plane β y v z H)))=0:=by
  rw[←plane5,←plane5,←plane5,triple_zero _ hh.le,map_zero]
 have hk':plane β y v z K=0:=by
  have hs:=congrArg (plane β y v z) hK
  rw[plane_pin,defect,cancel] at hs
  simp only[map_sub,map_mul,ha,hb,plane5,map_zero,mul_zero,zero_mul,sub_zero] at hs
  exact(mul_eq_zero.mp hs.symm).resolve_left hn
 have hl:pderiv 1 (plane β y v z (D K))=0:=by
  rw[←plane5,dr5,hk,D_zero,zero_add,plane4,hk',map_zero]
 refine cannot_balance (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (g:=g) (h:=i)
  hn h₀ h₁ h₂ h₃ hl hu hv hw hx ?_
 have ht':D (pderiv 5 (sndDet P Q)) =
   pderiv 5 (D (sndDet P Q))-pderiv 4 (sndDet P Q):=by
  rw[dr5,add_sub_cancel_right]
 have hs:=congrArg (plane β y v z) (congrArg D hK)
 rw[pin_D,plane_pin,defect,cancel] at hs
 simp only[D_sub,D_mul,ht',map_sub,map_mul,map_add,plane4,plane5,
  ha,hd,hb,hm,hk',zero_mul,mul_zero,map_zero,add_zero,zero_add,sub_zero] at hs
 simpa only[mul_comm,mul_left_comm,mul_assoc,pderiv_mul,map_sub] using hs

end Aster71.Plane.QuadTaylor.Rank
end
