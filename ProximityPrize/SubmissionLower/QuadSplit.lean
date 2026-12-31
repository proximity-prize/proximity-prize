import ProximityPrize.SubmissionLower.QuadLift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.Quad
open Finset
variable{E:Type} [Field E]
variable{i:Option (Fin 3)}{t d c w r s m n:ℕ}{p q:B E}{H P:Stack E}
set_option maxHeartbeats 1800000
def Priced(i:Option (Fin 3))(t w d:ℕ)(p:B E):Prop:=
 p≠0→t*level i p+w≤d

def Fits(i:Option (Fin 3))(t w d:ℕ)(p:Stack E):Prop:=
 ∀j:ℕ,Priced i t (w*j) d (p.coeff j)

theorem Priced.neg(hp:Priced i t w d p):Priced i t w d (-p):=by
 intro h
 simpa only[level,map_neg,MvPolynomial.degreeOf_neg] using hp (neg_ne_zero.mp h)

theorem Priced.add(hp:Priced i t w d p)(hq:Priced i t w d q):
  Priced i t w d (p+q):=by
 by_cases h:p=0
 · rw[h,zero_add];exact hq
 by_cases h':q=0
 · rw[h',add_zero];exact hp
 intro _
 have he:level i (p+q)≤ max (level i p) (level i q):=by
  unfold level;rw[map_add];apply MvPolynomial.degreeOf_add_le
 refine(Nat.add_le_add_right (Nat.mul_le_mul_left t he) w).trans ?_
 rcases max_choice (level i p) (level i q) with he|he
 · rw[he];exact hp h
 · rw[he];exact hq h'

theorem Priced.mul(hp:Priced i t w d p)(hq:Priced i t r s q):
  Priced i t (w+r) (d+s) (p*q):=by
 intro h
 have h₁:=hp (left_ne_zero_of_mul h)
 have h₂:=hq (right_ne_zero_of_mul h)
 have he:level i (p*q)≤level i p+level i q:=by
  unfold level;rw[map_mul];apply MvPolynomial.degreeOf_mul_le
 refine(Nat.add_le_add_right (Nat.mul_le_mul_left t he) _).trans ?_
 rw[Nat.mul_add];omega

theorem Priced.pow(hp:Priced i t w d p)(j:ℕ):
  Priced i t (j*w) (j*d) (p^j):=by
 induction j with
 | zero=>
  intro _
  simp[level]
 | succ j ih=>
  rw[pow_succ,Nat.succ_mul,Nat.succ_mul]
  exact ih.mul hp

theorem Priced.sum{α:Type}{a:Finset α}{f:α→B E}
  (h:∀j∈a,Priced i t w d (f j)):
  Priced i t w d (∑j∈a,f j):=by
 classical
 induction a using Finset.induction_on with
 | empty=>simp[Priced]
 | @insert x a hx ih=>
  rw[sum_insert hx]
  exact(h _ (mem_insert_self ..)).add (ih (fun j hj=>h _ (mem_insert_of_mem hj)))

theorem Priced.unit(i:Option (Fin 3))(t:ℕ):Priced i t 0 0 (1:B E):=by
 intro _
 simp[level]

theorem Priced.factor(hp:Priced i t w d p)(hn:p≠0)(hq:q^m∣p):
  m*(t*level i q)+w≤d:=by
 obtain⟨l,rfl⟩:=hq
 have hu:=hp hn
 have hl:=right_ne_zero_of_mul hn
 rcases eq_or_ne m 0 with rfl|hm
 · simpa using (Nat.le_of_add_left_le hu)
 have hq':q≠0:=fun h=>hn (by rw[h,zero_pow hm,zero_mul])
 unfold level at *
 rw[map_mul,map_pow,MvPolynomial.degreeOf_mul_eq,MvPolynomial.degreeOf_pow_eq] at hu
 · rw[Nat.mul_add,Nat.mul_left_comm t m] at hu;omega
 · exact(map_ne_zero_iff _ (MvPolynomial.optionEquivLeft E (Fin 3)).symm.injective).mpr hq'
 · apply pow_ne_zero
   exact(map_ne_zero_iff _ (MvPolynomial.optionEquivLeft E (Fin 3)).symm.injective).mpr hq'
 · exact(map_ne_zero_iff _ (MvPolynomial.optionEquivLeft E (Fin 3)).symm.injective).mpr hl

theorem level_some(i:Fin 3)(p:B E)(j:ℕ):
  MvPolynomial.degreeOf i (p.coeff j)≤level (some i) p:=by
 refine MvPolynomial.degreeOf_le_iff.mpr fun n hn=> ?_
 change _≤MvPolynomial.degreeOf (some i) _
 have hx:n.optionElim j∈((MvPolynomial.optionEquivLeft E (Fin 3)).symm p).support:=by
  rw[MvPolynomial.mem_support_iff, ←MvPolynomial.optionEquivLeft_coeff_coeff,
   AlgEquiv.apply_symm_apply]
  exact MvPolynomial.mem_support_iff.mp hn
 simpa using (MvPolynomial.degreeOf_le_iff (n:=some i)).mp le_rfl _ hx

theorem level_none(p:B E):level none p=p.natDegree:=by
 rw[level, ←MvPolynomial.natDegree_optionEquivLeft,AlgEquiv.apply_symm_apply]

theorem Priced.coords{i:Fin 3}(ht:0<t)
  (h:∀j,p.coeff j≠0→t*MvPolynomial.degreeOf i (p.coeff j)+w≤d):
  Priced (some i) t w d p:=by
 intro hp
 have hwd:w≤d:=Nat.le_of_add_left_le
  (h _ (Polynomial.coeff_natDegree (p:=p) ▸ Polynomial.leadingCoeff_ne_zero.mpr hp))
 suffices hs:level (some i) p≤(d-w)/t by
  have hh:=(Nat.le_div_iff_mul_le ht).mp hs
  rw[Nat.mul_comm] at hh
  omega
 refine MvPolynomial.degreeOf_le_iff.mpr fun n hn=> ?_
 have hx:=MvPolynomial.optionEquivLeft_coeff_coeff E
  ((MvPolynomial.optionEquivLeft E (Fin 3)).symm p) (n none) n.some
 rw[AlgEquiv.apply_symm_apply,Finsupp.optionElim_some] at hx
 have hn':n.some∈(p.coeff (n none)).support:=by
  rw[MvPolynomial.mem_support_iff,hx]
  exact MvPolynomial.mem_support_iff.mp hn
 have hc:=h _ (MvPolynomial.support_nonempty.mp ⟨_,hn'⟩)
 have hb:=(MvPolynomial.degreeOf_le_iff (n:=i)).mp le_rfl _ hn'
 have hf:=Nat.mul_le_mul_left t hb
 rw[Nat.le_div_iff_mul_le ht,Nat.mul_comm]
 simpa using hf.trans (Nat.le_sub_of_add_le hc)


def symmetric(H:Stack E):ℕ→B E
 | 0=>1+1
 | 1=> -H.coeff 1
 | n+2=> -H.coeff 1*symmetric H (n+1) +
  -(H.coeff 0*H.coeff 2)*symmetric H n

theorem symmetric_price(hf:Fits i t w d H)(k:ℕ):
  Priced i t (w*k) (d*k) (symmetric H k):=by
 induction k using Nat.twoStepInduction with
 | zero=>simpa only[symmetric,Nat.mul_zero] using (Priced.unit i t).add (Priced.unit i t)
 | one=>simpa only[symmetric,Nat.mul_one] using (hf 1).neg
 | more k ih ih'=>
  rw[symmetric]
  apply Priced.add
  · convert (hf 1).neg.mul ih' using 1<;>ring
  · convert ((hf 0).mul (hf 2)).neg.mul ih using 1<;>ring

/-- Sum of the two orientations of each pair of powers, with denominators cleared. -/
def pair(H:Stack E)(n a b:ℕ):B E:=
 H.coeff 0^a*H.coeff 2^(n-b)*symmetric H (b-a)

theorem term_price{a b:ℕ}(hf:Fits i t w d H)(hg:Fits i t w c P)
  (ha:a≤b)(hb:b≤n):
  Priced i t (w*2*n) (c*2+d*n) (P.coeff a*P.coeff b*pair H n a b):=by
 have h:=((hg a).mul (hg b)).mul ((((hf 0).pow a).mul ((hf 2).pow (n-b))).mul
  (symmetric_price hf (b-a)))
 obtain⟨z,rfl⟩:=Nat.exists_eq_add_of_le hb
 obtain⟨y,rfl⟩:=Nat.exists_eq_add_of_le ha
 simp only[Nat.add_sub_cancel_left] at h
 unfold pair
 simp only[Nat.add_sub_cancel_left]
 convert h using 1<;>ring

def twiceNorm(H P:Stack E)(n:ℕ):B E:=
 ∑a∈range (n+1), ∑b∈range (n+1),
  P.coeff a*P.coeff b*pair H n (min a b) (max a b)

theorem norm_price(hf:Fits i t w d H)(hg:Fits i t w c P)(n:ℕ):
  Priced i t (w*2*n) (c*2+d*n) (twiceNorm H P n):=by
 apply Priced.sum
 intro a ha
 apply Priced.sum
 intro b hb
 rcases le_total a b with h|h
 · rw[min_eq_left h,max_eq_right h]
   exact term_price hf hg h (Nat.le_of_lt_succ (mem_range.mp hb))
 · rw[min_eq_right h,max_eq_left h,mul_comm (P.coeff a)]
   exact term_price hf hg h (Nat.le_of_lt_succ (mem_range.mp ha))


section Roots

variable{Φ:Type} [Field Φ]
variable{ρ:B E →+* Polynomial Φ}{x y:Polynomial Φ}

theorem map_symmetric(hs:ρ (H.coeff 2)*(x+y)= -ρ (H.coeff 1))
  (hp:ρ (H.coeff 2)*(x*y)=ρ (H.coeff 0))(j:ℕ):
  ρ (symmetric H j)=(ρ (H.coeff 2)*x)^j+(ρ (H.coeff 2)*y)^j:=by
 induction j using Nat.twoStepInduction with
 | zero=>simp[symmetric]
 | one=>
  rw[symmetric,map_neg, ←hs]
  ring
 | more j ih ih'=>
  rw[symmetric,map_add,map_mul,map_neg,←hs,ih',map_mul,map_neg,map_mul,←hp,ih]
  ring

theorem map_pair(hs:ρ (H.coeff 2)*(x+y)= -ρ (H.coeff 1))
  (hp:ρ (H.coeff 2)*(x*y)=ρ (H.coeff 0)){a b:ℕ}(ha:a≤b)(hb:b≤n):
  ρ (pair H n a b)=ρ (H.coeff 2)^n*(x^a*y^b+y^a*x^b):=by
 obtain⟨u,rfl⟩:=Nat.exists_eq_add_of_le hb
 obtain⟨v,rfl⟩:=Nat.exists_eq_add_of_le ha
 rw[pair,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,map_mul,map_mul,map_pow,map_pow,
  ←hp,map_symmetric hs hp]
 ring

theorem map_pair_min(hs:ρ (H.coeff 2)*(x+y)= -ρ (H.coeff 1))
  (hp:ρ (H.coeff 2)*(x*y)=ρ (H.coeff 0)){a b:ℕ}(ha:a≤n)(hb:b≤n):
  ρ (pair H n (min a b) (max a b))=ρ (H.coeff 2)^n*(x^a*y^b+y^a*x^b):=by
 rcases le_total a b with h|h
 · rw[min_eq_left h,max_eq_right h,map_pair hs hp h hb]
 · rw[min_eq_right h,max_eq_left h,map_pair hs hp h ha]
   ring


theorem map_twiceNorm(hs:ρ (H.coeff 2)*(x+y)= -ρ (H.coeff 1))
  (hp:ρ (H.coeff 2)*(x*y)=ρ (H.coeff 0))(hn:P.natDegree≤n):
  ρ (twiceNorm H P n)=ρ (H.coeff 2)^n *
   (P.eval₂ ρ x*P.eval₂ ρ y+P.eval₂ ρ y*P.eval₂ ρ x):=by
 rw[twiceNorm,map_sum]
 rw[Polynomial.eval₂_eq_sum_range' ρ (p:=P) (n:=n+1) (by omega) x,
   Polynomial.eval₂_eq_sum_range' ρ (p:=P) (n:=n+1) (by omega) y]
 rw[sum_mul,sum_mul,←sum_add_distrib,mul_sum]
 refine sum_congr rfl fun a ha=> ?_
 rw[map_sum,mul_sum,mul_sum,←sum_add_distrib,mul_sum]
 refine sum_congr rfl fun b hb=> ?_
 rw[map_mul,map_mul,map_pair_min hs hp (Nat.le_of_lt_succ (mem_range.mp ha))
  (Nat.le_of_lt_succ (mem_range.mp hb))]
 ring

end Roots


variable{a b l u v:ℕ}

def Supported(P:Stack E)(a w n l:ℕ):Prop:=
 ∀i j:ℕ,(P.coeff i).coeff j≠0→j≤l ∧
  MvPolynomial.degreeOf 0 ((P.coeff i).coeff j)+i≤a ∧
  MvPolynomial.degreeOf 1 ((P.coeff i).coeff j)+3*i≤w ∧
  2*MvPolynomial.degreeOf 2 ((P.coeff i).coeff j)+3*i≤n

theorem Supported.label(h:Supported P a w n l)(i:ℕ):
  (P.coeff i).natDegree≤l:=by
 refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj=> ?_
 exact by_contra fun hn=>hj.not_ge (h i j hn).1

theorem Supported.fitT(h:Supported P a w n l):Fits none 1 0 l P:=by
 intro i _
 simpa only[level_none,one_mul,zero_mul,add_zero] using h.label i

theorem Supported.fit0(h:Supported P a w n l):Fits (some 0) 1 1 a P:=by
 intro i
 refine Priced.coords (by decide) (fun j hj=> ?_)
 simpa only[one_mul] using (h i j hj).2.1

theorem Supported.fit1(h:Supported P a w n l):Fits (some 1) 1 3 w P:=by
 intro i
 refine Priced.coords (by decide) (fun j hj=> ?_)
 simpa only[one_mul] using (h i j hj).2.2.1

theorem Supported.fit2(h:Supported P a w n l):Fits (some 2) 2 3 n P:=by
 intro i
 exact Priced.coords (by decide) (fun j hj=>(h i j hj).2.2.2)


structure Caps(G:B E) (m a b w n u v l:ℕ):Prop where
 label:m*G.natDegree≤2*l
 d0:m*level (some 0) G+2*v≤2*a+b*v
 d1:m*level (some 1) G+6*v≤2*w+7*v
 d2:2*m*level (some 2) G+6*v≤2*n+u*v

theorem norm_caps(hH:Supported H b 7 u 0)(hP:Supported P a w n l)
  (hn:twiceNorm H P v≠0)(hd:q^m∣twiceNorm H P v):
  Caps q m a b w n u v l:=by
 constructor
 · have h:=(norm_price hH.fitT hP.fitT v).factor hn hd
   rw[level_none] at h
   simpa[two_mul,Nat.mul_two] using h
 · have h:=(norm_price hH.fit0 hP.fit0 v).factor hn hd
   simpa[Nat.mul_comm a 2] using h
 · have h:=(norm_price hH.fit1 hP.fit1 v).factor hn hd
   simpa[Nat.mul_comm w 2] using h
 · have h:=(norm_price hH.fit2 hP.fit2 v).factor hn hd
   rw[←Nat.mul_assoc,Nat.mul_comm m 2] at h
   simpa[Nat.mul_comm n 2] using h

end Aster71.Plane.Quad
end
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial
variable{E:Type} [Field E]{G:B E}
variable{a w l:ℕ}
def perm:Option (Fin 3)→Fin 4
 | none=>3
 | some i=> ![1,2,0] i

theorem perm_injective:Function.Injective perm:=by
 intro i j
 cases i with
 | none=>cases j with
  | none=>exact fun _=>rfl
  | some j=>fin_cases j<;>decide
 | some i=>
  cases j with
  | none=>fin_cases i<;>decide
  | some j=>fin_cases i<;>fin_cases j<;>decide

def frontV(G:B E):MvPolynomial (Fin 4) E:=
 rename perm ((optionEquivLeft E (Fin 3)).symm G)

theorem level_frontV(G:B E)(j:Option (Fin 3)):
  degreeOf (perm j) (frontV G)=level j G:=
 degreeOf_rename_of_injective perm_injective j

theorem solveV(G:B E)(hd:level (some 2) G=1)
  (hy:level (some 0) G≤a)(hv:level (some 1) G≤w)
  (ht:G.natDegree≤l):
  ∃P Q:A E,Q≠0 ∧
   (∀R∈({P,Q}:Set (A E)),degreeOf 0 R≤a∧degreeOf 1 R≤w∧degreeOf 2 R≤l) ∧
   ∀y v u s:E,(G.map (eval ![y,v,u])).eval s=0 →
    eval ![y,v,s] Q*u=eval ![y,v,s] P:=by
 let F:=(finSuccEquiv E 3) (frontV G)
 have hf:F.natDegree=1:=by
  rw[←level_frontV G (some 2)] at hd
  exact(natDegree_finSuccEquiv (frontV G)).trans hd
 have hl (j:ℕ):degreeOf 0 (F.coeff j)≤a∧degreeOf 1 (F.coeff j)≤w ∧
   degreeOf 2 (F.coeff j)≤l:=by
  refine⟨(degreeOf_coeff_finSuccEquiv _ (0:Fin 3) _).trans ?_,
   (degreeOf_coeff_finSuccEquiv _ (1:Fin 3) _).trans ?_,
   (degreeOf_coeff_finSuccEquiv _ (2:Fin 3) _).trans ?_⟩
  · exact(level_frontV G (some 0)).trans_le hy
  · exact(level_frontV G (some 1)).trans_le hv
  · exact(level_frontV G none).trans_le ((level_none G).trans_le ht)
 refine⟨-F.coeff 0,F.coeff 1,?_,?_,?_⟩
 · rw[←hf,Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr (fun h=>by
    rw[h,Polynomial.natDegree_zero] at hf;contradiction)
 · intro R hR
   rcases hR with rfl|hR
   · simpa only[degreeOf_neg] using hl 0
   · exact(show R=F.coeff 1 from hR) ▸ hl 1
 intro y v u s hz
 have he:(F.map (eval ![y,v,s])).eval u=0:=by
  rw[show F=_ from rfl, ←eval_eq_eval_mv_eval',frontV,eval_rename]
  have he:(Fin.cons u ![y,v,s]:Fin 4→E) ∘ perm =
    (fun o=>Option.elim o s ![y,v,u]):=by
   funext o
   cases o with
   | none=>rfl
   | some j=>fin_cases j<;>rfl
  rw[he,optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,hz]
 rw[Polynomial.eval_map,Polynomial.eval₂_eq_sum_range' _ (p:=F) (n:=2) (by omega),
  Finset.sum_range_succ,Finset.sum_range_one,pow_zero,pow_one,mul_one] at he
 rw[map_neg]
 exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans he)

end Aster71.Plane.Quad
end
