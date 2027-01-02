import ProximityPrize.SubmissionLower.LegacyPart155
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace baw.Lift.mWw
open Polynomial Module Finset
open scoped Classical Polynomial
variable{L:Type} [Field L]{d:ℕ}
/-- Remove a highest nonzero coefficient, losing at most one dimension. -/
theorem peel(V:Submodule L L[X])[Module.Finite L V](hv:0<finrank L V)
  (hd:∀f∈V,f.natDegree≤d):
  ∃f∈V,f≠0∧ ∃W:Submodule L L[X],W≤V∧finrank L V≤finrank L W+1 ∧
   ∀g∈W,g≠0→ g.natDegree<f.natDegree:=by
 letI:Nontrivial V:=finrank_pos_iff.mp hv
 obtain⟨v,hv'⟩:=exists_ne (0:V)
 let P (n:ℕ):= ∃f∈V,f≠0∧f.natDegree=n
 have hP:P v.val.natDegree:=⟨v,v.property,fun h=>hv' (Subtype.ext h),rfl⟩
 obtain⟨f,hf,hn,hmax⟩:=Nat.findGreatest_spec (P:=P) (hd v v.property) hP
 let z:=(lcoeff L f.natDegree).comp V.subtype
 refine⟨f,hf,hn,z.ker.map V.subtype,?_,?_,?_⟩
 · rintro _ ⟨g,_,rfl⟩
   exact g.property
 · rw[Submodule.finrank_map_subtype_eq]
   have hl:=z.range.finrank_le
   rw[Module.finrank_self] at hl
   have:=z.finrank_range_add_finrank_ker
   omega
 rintro _ ⟨g,hg,rfl⟩ hne
 change (g:L[X])≠0 at hne
 have hu:(g:L[X]).natDegree≤f.natDegree:=by
  rw[hmax]
  exact Nat.le_findGreatest (P:=P) (hd g g.property) ⟨g,g.property,hne,rfl⟩
 refine lt_of_le_of_ne hu ?_
 intro he
 have hz:(g:L[X]).coeff f.natDegree=0:=hg
 rw[←he] at hz
 exact leadingCoeff_ne_zero.mpr hne hz
theorem three(V:Submodule L L[X])[Module.Finite L V](hr:3≤finrank L V)
  (hd:∀f∈V,f.natDegree≤d):
  ∃f:Fin 3→ L[X],(∀i,f i∈V)∧(∀i,f i≠0) ∧
   (f 0).natDegree<(f 1).natDegree∧(f 1).natDegree<(f 2).natDegree:=by
 obtain⟨h,hh,nh,W,hw,hW,hh'⟩:=peel V (by omega) hd
 letI:=Submodule.finiteDimensional_of_le hw
 obtain⟨g,hg,ng,U,hu,hU,hg'⟩:=peel W (by omega) (fun p hp=>hd p (hw hp))
 letI:=Submodule.finiteDimensional_of_le hu
 obtain⟨f,hf,nf,_⟩:=peel U (by omega) (fun p hp=>hd p (hw (hu hp)))
 refine⟨![f,g,h],?_,?_,hg' f hf nf,hh' g hg ng⟩
 · intro i
   fin_cases i
   · exact hw (hu hf)
   · exact hw hg
   · exact hh
 · intro i
   fin_cases i
   · exact nf
   · exact ng
   · exact nh
def entry(f:L[X])(i:ℕ):=Polynomial.X^i*hasseDeriv i f
theorem mWz(f:L[X])(i n:ℕ):
  (entry f i).coeff n=(n.choose i:L)*f.coeff n:=by
 rw[entry,coeff_X_pow_mul']
 split
 · rename_i h
   rw[hasseDeriv_coeff,Nat.sub_add_cancel h]
 · rename_i h
   simp[Nat.choose_eq_zero_of_lt (not_le.mp h)]
theorem mWA(f:L[X])(i:ℕ):(entry f i).natDegree≤f.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[mWz,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
theorem mWx(n:ℕ):(2:L)*(n.choose 2:L)=n*((n:L)-1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.choose_succ_succ,Nat.choose_one_right]
  push_cast
  linear_combination ih
def table(f:Fin 3→ L[X]):Matrix (Fin 3) (Fin 3) L[X]:=
 Matrix.of fun i j=>entry (f i) j.val
theorem mWB(f:Fin 3→ L[X]):
  let a:=(f 0).natDegree
  let b:=(f 1).natDegree
  let c:=(f 2).natDegree
  (2:L)*(table f).det.coeff (a+b+c) =
   ((b:L)-a)*((c:L)-a)*((c:L)-b) *
    (f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff:=by
 intro a b c
 have h (i j k:ℕ):
   (entry (f 0) i*entry (f 1) j*entry (f 2) k).coeff (a+b+c) =
    ((a.choose i:L)*(f 0).leadingCoeff) *
    ((b.choose j:L)*(f 1).leadingCoeff) *
    ((c.choose k:L)*(f 2).leadingCoeff):=by
  rw[coeff_mul_add_eq_of_natDegree_le
   (natDegree_mul_le.trans (Nat.add_le_add (mWA (f 0) i) (mWA (f 1) j)))
   (mWA (f 2) k),
   coeff_mul_add_eq_of_natDegree_le (mWA (f 0) i) (mWA (f 1) j)]
  simp only[mWz,coeff_natDegree]
  rfl
 simp only[Matrix.det_fin_three,table,Matrix.of_apply,coeff_sub,coeff_add,h]
 change (2:L)*_=_
 norm_num[Nat.choose_one_right]
 let l:=(f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff
 have ha:=mWx (L:=L) a
 have hb:=mWx (L:=L) b
 have hc:=mWx (L:=L) c
 linear_combination
  ((c:L)-b)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*ha +
  ((a:L)-c)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*hb +
  ((b:L)-a)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*hc
theorem mWC{f:Fin 3→ L[X]}
  (hd:∀i,(f i).natDegree≤d)(hn:∀i,f i≠0)
  (hab:(f 0).natDegree<(f 1).natDegree)(hbc:(f 1).natDegree<(f 2).natDegree)
  (hchar:∀i≤d, ∀j≤d,(i:L)=j→i=j):(table f).det≠0:=by
 have hs (i j:Fin 3) (h:(f i).natDegree<(f j).natDegree):
   ((f j).natDegree:L)-(f i).natDegree≠0:=
  sub_ne_zero.mpr (fun e=>h.ne (hchar _ (hd i) _ (hd j) e.symm))
 have hl (i:Fin 3):=leadingCoeff_ne_zero.mpr (hn i)
 have hh:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (hs 0 1 hab) (hs 0 2 (lt_trans hab hbc))) (hs 1 2 hbc)) (hl 0)) (hl 1)) (hl 2)
 intro hz
 have he:=mWB f
 dsimp only at he
 rw[hz,coeff_zero,mul_zero] at he
 exact hh he.symm
theorem mWy(V:Submodule L L[X])[Module.Finite L V](hr:3≤finrank L V)
  (hd:∀f∈V,f.natDegree≤d)(hchar:∀i≤d, ∀j≤d,(i:L)=j→i=j):
  ∃T:L[X],T≠0∧ ∀x,T.eval x≠0→ ∀v:Fin 3→ L,
   ∃f∈V, ∀i:Fin 3,(hasseDeriv i.val f).eval x=v i:=by
 obtain⟨f,hf,hn,hab,hbc⟩:=three V hr hd
 have hh:=mWC (fun i=>hd (f i) (hf i)) hn hab hbc hchar
 refine⟨Polynomial.X*(table f).det,mul_ne_zero X_ne_zero hh,?_⟩
 intro x hx v
 rw[eval_mul,eval_X] at hx
 have hx':=left_ne_zero_of_mul hx
 have he:=right_ne_zero_of_mul hx
 let B:=((evalRingHom x).mapMatrix (table f)).transpose
 have hunit:IsUnit B:=by
  rw[Matrix.isUnit_iff_isUnit_det]
  unfold B
  rw[Matrix.det_transpose,←RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr he
 obtain⟨c,hc⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  (fun i:Fin 3=>x^i.val*v i)
 refine⟨∑j,c j•f j,V.sum_mem (fun j _=>V.smul_mem _ (hf j)),?_⟩
 intro i
 have h:=congrFun hc i
 apply mul_left_cancel₀ (pow_ne_zero i.val hx')
 rw[←h]
 simp only[map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul,
  Finset.mul_sum,Matrix.mulVec,dotProduct]
 apply Finset.sum_congr rfl
 intro j _
 change x^i.val*(c j*(hasseDeriv i.val (f j)).eval x) =
  (entry (f j) i.val).eval x*c j
 rw[entry,eval_mul,eval_pow,eval_X]
 ring
end baw.Lift.mWw
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace kbI
noncomputable section
open Polynomial dZV Module
open scoped Classical
private theorem mWD(P:MvPolynomial (Fin 3) lEy)(v:Fin 3→lEy)(j:ℕ):
  (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (v i)*Polynomial.X) P).coeff j =
   MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P):=by
 classical
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
 change _=MvPolynomial.eval₂Hom (RingHom.id _) v _
 rw[map_sum,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro m _
 rw[MvPolynomial.eval₂Hom_monomial]
 simp only[Finsupp.prod,mul_pow,Finset.prod_mul_distrib, ←map_pow (Polynomial.C (R:=lEy)),
  ←map_prod (Polynomial.C (R:=lEy)), ←map_mul (Polynomial.C (R:=lEy)), ←mul_assoc,Finset.prod_pow_eq_pow_sum,
  Polynomial.coeff_C_mul_X_pow,RingHom.id_apply,Finsupp.degree_apply]
 split_ifs<;>simp_all
private theorem mWE(P:Row 3)(S U:(Polynomial lEy))(x:lEy):
  (line P S U).map (evalRingHom x) =
   MvPolynomial.eval₂ Polynomial.C (fun i:Fin 3=>Polynomial.C ((jet U i).eval x) *
    Polynomial.X) (MvPolynomial.map (evalRingHom x) (lEA P S)):=by
 let f:=evalRingHom x
 let g (i:Fin 3):(Polynomial lEy):=Polynomial.C (f (jet U i))*Polynomial.X
 change (mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
  (fun i:Fin 3=>Polynomial.C (jet S i)+Polynomial.C (jet U i)*Polynomial.X) P) =
  MvPolynomial.eval₂Hom Polynomial.C g
   (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
    (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P))
 rw[MvPolynomial.hom_eval₂,MvPolynomial.eval₂Hom_map_hom]
 change _=MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
  (MvPolynomial.eval₂Hom MvPolynomial.C
   (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P)
 rw[MvPolynomial.map_eval₂Hom]
 have hl:(mapRingHom f).comp Polynomial.C=Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 have hr:(MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
   Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 rw[hl,hr]
 congr 1
 funext i
 simp[g,add_comm]
theorem ke7(P:Row 3)(S:Polynomial lEy)
  (V:Submodule lEy (Polynomial lEy))[Module.Finite lEy V]{D:ℕ}
  (hr:3≤finrank lEy V)(hd:∀f∈V,f.natDegree≤D)
  (hchar:∀i≤D, ∀j≤D,(i:lEy)=j→i=j)
  (d:ℕ)(h:∀U∈V, ∀j<d,(line P S U).coeff j=0):
  dZZ P S d:=by
 obtain⟨L,hL,hdir⟩:=baw.Lift.mWw.mWy V hr hd hchar
 intro m hm
 change d≤ m.degree
 by_contra! hlt
 have hz (x:lEy) (hx:L.eval x≠0):((lEA P S).coeff m).eval x=0:=by
  let A:=MvPolynomial.map (evalRingHom x) (lEA P S)
  let Q:=MvPolynomial.homogeneousComponent m.degree A
  have hQ:Q=0:=by
   apply(MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
   intro v
   obtain⟨V,hV,hv⟩:=hdir x hx v
   have heval:=congrArg (evalRingHom x) (h V hV m.degree hlt)
   rw[map_zero, ←Polynomial.coeff_map,mWE] at heval
   let a6O (u:Fin 3→lEy):=
    (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (u i)*Polynomial.X) A).coeff
     m.degree
   have hdir:=congrArg a6O (funext hv)
   have hvanish:a6O v=0:=hdir.symm.trans heval
   simpa only[a6O,mWD] using hvanish
  have hcoeff:=congrArg (fun F:MvPolynomial (Fin 3) lEy=>F.coeff m) hQ
  simpa[Q,MvPolynomial.coeff_homogeneousComponent,A,MvPolynomial.coeff_map]
   using hcoeff
 have hzero:(lEA P S).coeff m=0:=by
  apply eq_zero_of_infinite_isRoot
  refine(finite_setOfPred_isRoot hL).infinite_compl.mono ?_
  intro x hx
  exact hz x hx
 exact MvPolynomial.mem_support_iff.mp hm hzero
end
end kbI
