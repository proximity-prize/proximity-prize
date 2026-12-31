import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
variable{k L Φ:Type} [Field k][Field L][Field Φ]{n:ℕ}
private abbrev Row(n:ℕ)(k:Type)[Field k]:=MvPolynomial (Fin n) (Polynomial k)

private def roll(n:ℕ):Row (n+1) k ≃ₐ[Polynomial k] Polynomial (Row n k):=
 (renameEquiv (Polynomial k) (finRotate (n+1))).trans (finSuccEquiv (Polynomial k) n)

private theorem roll_deg(F:Row (n+1) k):(roll n F).natDegree=degreeOf (Fin.last n) F:=by
 have he:finRotate (n+1) (Fin.last n)=0:=finRotate_last
 rw[roll,AlgEquiv.trans_apply,MvPolynomial.natDegree_finSuccEquiv,
  MvPolynomial.renameEquiv_apply,←he,MvPolynomial.degreeOf_rename_of_injective]
 exact(finRotate (n+1)).injective

private def expo(m:Fin n →₀ ℕ)(j:ℕ):Fin (n+1) →₀ ℕ:=
 Finsupp.mapDomain (finRotate (n+1)).symm (m.cons j)

private theorem expo_cast(m:Fin n →₀ ℕ)(j:ℕ)(i:Fin n):
  expo m j i.castSucc=m i:=by
 simp only[expo,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,
  show finRotate (n+1) i.castSucc=i.succ from finRotate_of_lt i.isLt,Finsupp.cons_succ]

private theorem expo_last(m:Fin n →₀ ℕ)(j:ℕ):expo m j (Fin.last n)=j:=by
 simp only[expo,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,finRotate_last,Finsupp.cons_zero]

private theorem roll_coeff(F:Row (n+1) k)(j:ℕ)(m:Fin n →₀ ℕ):
  ((roll n F).coeff j).coeff m=F.coeff (expo m j):=by
 rw[roll,AlgEquiv.trans_apply,finSuccEquiv_coeff_coeff,renameEquiv_apply]
 have he:Finsupp.mapDomain (finRotate (n+1)) (expo m j)=m.cons j:=by
  ext i
  simp only[expo,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
 rw[←he,coeff_rename_mapDomain _ (finRotate (n+1)).injective]

private theorem roll_eval(ι:Polynomial k →+* L)(g:Fin n→ L)
  (h:Fin (n+1)→ L)(hh:∀i:Fin n,h i.castSucc=g i)(F:Row (n+1) k):
  (roll n F).eval₂ (eval₂Hom ι g) (h (Fin.last n))=eval₂Hom ι h F:=by
 induction F using MvPolynomial.induction_on with
 | C a=>simp[roll,MvPolynomial.finSuccEquiv_apply]
 | add F G hF hG=>simp[hF,hG]
 | mul_X F i hF=>
  rw[map_mul,map_mul,Polynomial.eval₂_mul,hF,eval₂Hom_X']
  refine Fin.lastCases ?_ (fun j=> ?_) i
  · simp[roll,finRotate_last,finSuccEquiv_X_zero]
  · simp[roll,show finRotate (n+1) j.castSucc=j.succ from finRotate_of_lt j.isLt,
     hh,finSuccEquiv_X_succ]

private def levels(R:Row 4 k)(j:ℕ):Polynomial (Row 2 k):=
 roll 2 ((roll 3 R).coeff j)

private theorem wt(R:Row 4 k)(hwt:weightedTotalDegree Fin.val R≤7)
  (j:ℕ)(hj:j≤2):
  2*(levels R j).natDegree+3*j≤7 ∧
  (∀i,2*i+3*j≤7→degreeOf 1 ((levels R j).coeff i)+2*i+3*j≤7):=by
 have hw (m:Fin 3 →₀ ℕ) (hm:m∈((roll 3 R).coeff j).support):
   m 1+2*m 2+3*j≤7:=by
  have hme:expo m j∈R.support:=by simpa only[mem_support_iff,roll_coeff] using hm
  have he:Finsupp.weight Fin.val (expo m j)≤7:=
   (Finset.le_sup (f:=Finsupp.weight Fin.val) hme).trans hwt
  rw[Finsupp.weight_eq_sum] at he
  simp[Fin.sum_univ_succ,smul_eq_mul] at he
  rw[show(1:Fin 4)=(1:Fin 3).castSucc by rfl,
    show(2:Fin 4)=(2:Fin 3).castSucc by rfl,
    show(3:Fin 4)=Fin.last 3 by rfl,
    expo_cast,expo_cast,expo_last] at he
  omega
 constructor
 · rw[levels,roll_deg]
   suffices degreeOf (Fin.last 2) ((roll 3 R).coeff j)≤(7-3*j)/2 by omega
   rw[degreeOf_eq_sup]
   exact Finset.sup_le fun i hi=>by change i 2≤_;have:=hw i hi;omega
 · intro i hi
   suffices degreeOf 1 ((levels R j).coeff i)≤7-3*j-2*i by omega
   rw[degreeOf_eq_sup]
   refine Finset.sup_le fun m hm=> ?_
   have ht:expo m i∈((roll 3 R).coeff j).support:=by
    simpa only[mem_support_iff,levels,roll_coeff] using hm
   have he:=hw _ ht
   rw[show(1:Fin 3)=(1:Fin 2).castSucc by rfl,
     show(2:Fin 3)=Fin.last 2 by rfl,expo_cast,expo_last] at he
   omega

private theorem row_eval(ι:k →+* L)(x y v:L)(ν:L →+* Φ)(V:Φ)
  (Q:Row 3 k):
  ((roll 2 Q).map (eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v])).eval₂ ν V =
   eval₂Hom (Polynomial.eval₂RingHom (ν.comp ι) (ν x)) ![ν y,ν v,V] Q:=by
 have hm:ν.comp (eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v]) =
   eval₂Hom (Polynomial.eval₂RingHom (ν.comp ι) (ν x)) ![ν y,ν v]:=by
  ext i<;>first | (simp;done) | (fin_cases i<;>simp)
 rw[Polynomial.eval₂_map,hm]
 exact roll_eval _ ![ν y,ν v] ![ν y,ν v,V] (by intro i;fin_cases i<;>rfl) Q

private theorem read_W(ι:k →+* L)(x y v:L)(ν:L →+* Φ)(V W:Φ)
  (R:Row 4 k):
  (roll 3 R).eval₂ (eval₂Hom (Polynomial.eval₂RingHom (ν.comp ι) (ν x)) ![ν y,ν v,V]) W =
   eval₂Hom (Polynomial.eval₂RingHom (ν.comp ι) (ν x)) ![ν y,ν v,V,W] R:=
 roll_eval _ ![ν y,ν v,V] ![ν y,ν v,V,W] (by intro i;fin_cases i<;>rfl) R

theorem coeff_extract(θ:k →+* L)(x y v:L)(ν:L →+* Φ)(V W:Φ)
  (R:MvPolynomial (Fin 4) (Polynomial k))
  (hwt:weightedTotalDegree Fin.val R≤7)(hR:degreeOf 3 R=2)
  (hker:∀P:MvPolynomial (Fin 4) (Polynomial k),
   eval₂Hom (Polynomial.eval₂RingHom (ν.comp θ) (ν x)) ![ν y,ν v,V,W] P=0↔R∣P):
  ∃(E B₂:L) (B D:Polynomial L),
   E≠0∧B.natDegree≤2∧D.natDegree≤3∧B.coeff 2=B₂ ∧
   ν E*W^2=B.eval₂ ν V*W-D.eval₂ ν V ∧
   ∃A C:MvPolynomial (Fin 2) (Polynomial k),
    let M:=eval₂Hom (Polynomial.eval₂RingHom θ x) ![y,v]
    A≠0∧degreeOf 1 A≤1∧degreeOf 1 C=0 ∧
     ∀z:L,E*z=B₂→M A*z=M C:=by
 let M:=eval₂Hom (Polynomial.eval₂RingHom θ x) ![y,v]
 let A:=(levels R 2).coeff 0
 let T:=(levels R 1).coeff 2
 let U:=eval₂Hom (Polynomial.eval₂RingHom (ν.comp θ) (ν x)) ![ν y,ν v,V]
 have h₂:=wt R hwt 2 (by decide)
 have h₁:=wt R hwt 1 (by decide)
 have h₀:=wt R hwt 0 (by decide)
 have ha:(levels R 2).natDegree=0:=by omega
 have hi (j:ℕ):U ((roll 3 R).coeff j)=((levels R j).map M).eval₂ ν V:=
  (row_eval θ x y v ν V ((roll 3 R).coeff j)).symm
 have ha':U ((roll 3 R).coeff 2)=ν (M A):=by
  rw[hi,Polynomial.eq_C_of_natDegree_eq_zero ha,Polynomial.map_C,Polynomial.eval₂_C]
 have hd:(roll 3 R).natDegree=2:=(roll_deg R).trans hR

 have hn:(roll 3 R).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (fun h=>by simp[h] at hd)
 have he:M A≠0:=by
  intro h
  let P:=(roll 3).symm (Pc ((roll 3 R).coeff 2))
  have hp:roll 3 P=Pc ((roll 3 R).coeff 2):=AlgEquiv.apply_symm_apply _ _
  have hdiv:R∣P:=by
   apply(hker P).mp
   rw[←read_W θ x y v ν V W P,hp,Polynomial.eval₂_C]
   exact ha'.trans (by rw[h,map_zero])
  have hi':=map_dvd (roll 3) hdiv
  rw[hp] at hi'
  have hm:=Polynomial.natDegree_le_of_dvd hi' (Polynomial.C_ne_zero.mpr hn)
  rw[hd,Polynomial.natDegree_C] at hm
  omega
 refine⟨M A,-M T,-((levels R 1).map M),(levels R 0).map M,he,?_,?_,?_,?_,?_⟩
 · rw[Polynomial.natDegree_neg]
   exact Polynomial.natDegree_map_le.trans (by omega)
 · exact Polynomial.natDegree_map_le.trans (by omega)
 · rw[Polynomial.coeff_neg,Polynomial.coeff_map]
 · have hz:(roll 3 R).eval₂ U W=0:=
    (read_W θ x y v ν V W R).trans ((hker R).mpr dvd_rfl)
   rw[Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hz
   simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
    ha',hi 0,hi 1] at hz
   rw[Polynomial.eval₂_neg]
   linear_combination hz
 · refine⟨A,-T,fun h=>he (by rw[h,map_zero]),?_,?_,?_⟩
   · have hw:=h₂.2 0 (by decide)
     dsimp only[A]
     omega
   · have hw:=h₁.2 2 (by decide)
     rw[degreeOf_neg]
     dsimp only[T]
     omega
   · intro z hz
     rw[map_neg]
     exact hz

#print axioms coeff_extract
end Aster71.Plane.QuadTaylor.Ray
end
