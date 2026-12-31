import ProximityPrize.SubmissionLower.QuadSplit
import ProximityPrize.SubmissionLower.QuadLift
import ProximityPrize.SubmissionLower.QuadCoeff
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 320000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
variable{f:Polynomial Φ}{G:B E}
local notation "ι" => algebraMap E Φ
local notation "pc" => Polynomial.C
def back(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):A E →+* Polynomial Φ:=
 eval₂Hom (Polynomial.C.comp ι) ![pc (φ (X 0)),pc (φ (X 1)),Polynomial.X]

theorem back_C(t:E):back φ (C t)=pc (ι t):=by
 simp[back]

theorem back_X(i:Fin 3):back φ (X i) =
  ![pc (φ (X 0)),pc (φ (X 1)),Polynomial.X] i:=eval₂Hom_X' ..

theorem restore_back(P:A E):
  (back φ P).eval (φ (X 2))=frontMap φ P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[frontMap,back_C]
 | add P Q hp hq=>rw[map_add,Polynomial.eval_add,hp,hq,map_add]
 | mul_X P i hp=>
  rw[map_mul,Polynomial.eval_mul,hp,map_mul,back_X]
  fin_cases i<;>simp[frontMap]

theorem back_coeff{F:Subfield Φ}(hc:∀c:E,ι c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)(P:A E)(n:ℕ):
  (back φ P).coeff n∈F:=by
 have hC (a:Φ) (ha:a∈F) (i:ℕ):(pc a).coeff i∈F:=by
  rw[Polynomial.coeff_C]
  split
  · exact ha
  · exact F.zero_mem
 induction P using MvPolynomial.induction_on generalizing n with
 | C a=>rw[back_C];exact hC _ (hc _) _
 | add P Q hp hq=>rw[map_add,Polynomial.coeff_add];exact F.add_mem (hp n) (hq n)
 | mul_X P i hp=>
  rw[map_mul,Polynomial.coeff_mul]
  refine F.sum_mem fun j _=>F.mul_mem (hp _) ?_
  rw[back_X]
  fin_cases i
  · exact hC _ hy _
  · exact hC _ hv _
  · change (Polynomial.X:Polynomial Φ).coeff _∈F
    rw[Polynomial.coeff_X]
    split
    · exact F.one_mem
    · exact F.zero_mem

theorem back_faithful{F:Subfield Φ}(hc:∀c:E,ι c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬ ∀i,IsAlgebraic F (f.coeff i)){P:A E}
  (he:AdjoinRoot.mk f (back φ P)=0):P=0:=by
 by_contra h
 have hne:back φ P≠0:=by
  intro hz
  apply h
  apply hinj
  rw[←restore_back,hz,Polynomial.eval_zero,map_zero]
 exact ht (coeff_algebraic hne (AdjoinRoot.mk_eq_zero.mp he) hm (back_coeff hc hy hv P))
def swapV:B E ≃ₐ[E] B E:=
 let π:Option (Fin 3) ≃ Fin 4:=Equiv.ofBijective perm
  ⟨perm_injective,(by
   intro i
   fin_cases i
   · exact⟨some 2,rfl⟩
   · exact⟨some 0,rfl⟩
   · exact⟨some 1,rfl⟩
   · exact⟨none,rfl⟩)⟩
 ((optionEquivLeft E (Fin 3)).symm.trans (renameEquiv E π)).trans (finSuccEquiv E 3)

theorem swapV_natDegree(G:B E):
  (swapV G).natDegree=level (some 2) G:=
 (natDegree_finSuccEquiv (frontV G)).trans (level_frontV G (some 2))

theorem back_swap(G:B E):
  (swapV G).eval₂ (back φ) (pc (φ (X 2)))=G.map (frontMap φ):=by
 have main (p:MvPolynomial (Option (Fin 3)) E):
   (finSuccEquiv E 3 (rename perm p)).eval₂ (back φ) (pc (φ (X 2))) =
   ((optionEquivLeft E (Fin 3)) p).map (frontMap φ):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp[finSuccEquiv_apply,frontMap,optionEquivLeft,back_C]
  | add P Q hp hq=>simp[hp,hq]
  | mul_X P i hp=>
   rw[map_mul,map_mul,Polynomial.eval₂_mul,hp,map_mul,Polynomial.map_mul]
   apply congrArg (fun x=>((optionEquivLeft E (Fin 3)) P).map (frontMap φ)*x)
   rw[rename_X]
   cases i with
   | none=>
    rw[show perm none=(2:Fin 3).succ by rfl,finSuccEquiv_X_succ,Polynomial.eval₂_C,back_X]
    simp[optionEquivLeft]
   | some j=>
    fin_cases j
    · erw [show perm (some (0:Fin 3))=(0:Fin 3).succ by rfl,
       finSuccEquiv_X_succ,Polynomial.eval₂_C,back_X]
      simp[optionEquivLeft,frontMap]
    · erw [show perm (some (1:Fin 3))=(1:Fin 3).succ by rfl,
       finSuccEquiv_X_succ,Polynomial.eval₂_C,back_X]
      simp[optionEquivLeft,frontMap]
    · erw [show perm (some (2:Fin 3))=0 by rfl,finSuccEquiv_X_zero,Polynomial.eval₂_X]
      simp[optionEquivLeft,frontMap]
 exact(main ((optionEquivLeft E (Fin 3)).symm G)).trans (by rw[AlgEquiv.apply_symm_apply])
def headP(G:B E):A E:= - (swapV G).coeff 0
def headQ(G:B E):A E:=(swapV G).coeff 1

theorem head_formula(hd:level (some 2) G=1):
  swapV G=pc (headQ G)*Polynomial.X-pc (headP G):=by
 have hg:=(swapV_natDegree G).trans hd
 obtain⟨a,b,he⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg.le
 simp[headQ,headP,he,Polynomial.coeff_X]

theorem headQ_ne(hd:level (some 2) G=1):headQ G≠0:=by
 have hg:=(swapV_natDegree G).trans hd
 rw[headQ,←hg,Polynomial.coeff_natDegree]
 exact Polynomial.leadingCoeff_ne_zero.mpr fun hz=>by simp[hz] at hg

theorem head_coprime(hi:Irreducible G)(hd:level (some 2) G=1):
  IsRelPrime (headP G) (headQ G):=by
 have hg:=(MulEquiv.irreducible_iff swapV).mpr hi
 intro d hdP hdQ
 obtain⟨a,ha⟩:=hdP
 obtain⟨b,hb⟩:=hdQ
 have he:swapV G=pc d*(pc b*Polynomial.X-pc a):=by
  rw[head_formula hd,ha,hb,map_mul,map_mul];ring
 rcases hg.isUnit_or_isUnit he with hu|hu
 · simpa using hu.map (Polynomial.evalRingHom 0)
 · have hj:=(swapV_natDegree G).trans hd
   have hz:d≠0:=by intro hz;exact headQ_ne hd (by rw[hb,hz,zero_mul])
   rw[he,Polynomial.natDegree_C_mul hz,Polynomial.natDegree_eq_zero_of_isUnit hu] at hj
   contradiction

theorem read_head(hd:level (some 2) G=1):
  G.map (frontMap φ)=back φ (headQ G)*pc (φ (X 2))-back φ (headP G):=by
 rw[←back_swap,head_formula hd,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
  Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_C]

theorem back_chain(D:Derivation ℤ (A E) (A E))
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (hc:∀a,T (back φ (C a))=back φ (D (C a)))
  (hv:∀i,T (back φ (X i)) =
   back φ (D (X i))+pc (φ (X 2))*back φ (pderiv 1 (X i))) (P:A E):
  T (back φ P)=back φ (D P)+pc (φ (X 2))*back φ (pderiv 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>rw[hc,pderiv_C,map_zero,mul_zero,add_zero]
 | add P Q hp hq=>
  rw[map_add,map_add,hp,hq,map_add,map_add,map_add,map_add]
  ring
 | mul_X P i hp=>
  rw[map_mul,Derivation.leibniz,hp,hv,Derivation.leibniz,Derivation.leibniz]
  simp only[smul_eq_mul,map_add,map_mul]
  ring

def tip(D:Derivation ℤ (A E) (A E))(P Q:A E):A E:=
 Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q

theorem tip_formula(D:Derivation ℤ (A E) (A E))
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (hc:∀a,T (back φ (C a))=back φ (D (C a)))
  (hv:∀i,T (back φ (X i)) =
   back φ (D (X i))+pc (φ (X 2))*back φ (pderiv 1 (X i)))
  (hw:T (pc (φ (X 2)))=pc (φ (X 3)))(hf:T f=0)
  (hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  let α:=(AdjoinRoot.mk f).comp (back φ)
  α (tip D (headP G) (headQ G))=(α (headQ G))^3*AdjoinRoot.mk f (pc (φ (X 3))):=by
 have hh:f∣T (G.map (frontMap φ)):=by
  obtain⟨g,hg⟩:=hs
  rw[hg,Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right .. 
 have he:=AdjoinRoot.mk_eq_zero.mpr hs
 have he':=AdjoinRoot.mk_eq_zero.mpr hh
 rw[read_head hd,map_sub,map_mul,sub_eq_zero] at he
 rw[read_head hd,map_sub,Derivation.leibniz,hw,back_chain D T hc hv,
  back_chain D T hc hv,smul_eq_mul,smul_eq_mul] at he'
 simp only[map_sub,map_add,map_mul] at he'
 simp only[tip,RingHom.comp_apply,map_sub,map_add,map_pow,map_mul,←he]
 linear_combination -(AdjoinRoot.mk f (back φ (headQ G)))^2*he'

def pushed(d:ℕ)(P Q:A E)(u:Fin 3 →₀ ℕ)(c:E):A E:=
 C c*(X 0)^u 0*(X 1)^u 1*P^u 2*Q^(d-u 2)

theorem back_monomial(hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ))
  {d:ℕ}{m:Fin 3 →₀ ℕ}(h:m 2≤d)(c:E):
  let α:=(AdjoinRoot.mk f).comp (back φ)
  α (pushed d (headP G) (headQ G) m c) =
   α (headQ G)^d*AdjoinRoot.mk f (pc (frontMap φ (monomial m c))):=by
 have he:=AdjoinRoot.mk_eq_zero.mpr hs
 rw[read_head hd,map_sub,map_mul,sub_eq_zero] at he
 have hmo:monomial m c=C c*((X 0)^m 0*((X 1)^m 1*(X 2)^m 2)):=by
  rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp)]
  simp[Fin.prod_univ_succ]
 dsimp only[RingHom.comp_apply]
 rw[hmo]
 conv_rhs=>lhs;rw[←Nat.sub_add_cancel h,pow_add]
 simp only[pushed,map_mul,map_pow,back_C,back_X,←he,mul_pow,frontMap,
  RingHom.comp_apply,rename_C,rename_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
  show φ (C c)=ι c from φ.commutes c]
 simp
 ring

theorem back_reduce(hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ))
  {d:ℕ}{p:A E}(h:degreeOf 2 p≤d):
  let α:=(AdjoinRoot.mk f).comp (back φ)
  ∃a,α a=α (headQ G)^d*AdjoinRoot.mk f (pc (frontMap φ p)):=by
 refine⟨∑m∈p.support,pushed d (headP G) (headQ G) m (p.coeff m),?_⟩
 rw[map_sum]
 conv_rhs=>rw[p.as_sum]
 rw[map_sum,map_sum,map_sum,Finset.mul_sum]
 exact Finset.sum_congr rfl fun m hm=>
  back_monomial hd hs ((le_degreeOf_of_mem_support 2 hm).trans h) _


theorem back_plain{p:A E}(h:degreeOf 2 p=0):
  back φ p=pc (frontMap φ p):=by
 rw[p.as_sum,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 have hz:=((le_degreeOf_of_mem_support 2 hm).trans h.le)
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp)]
 simp[Fin.prod_univ_succ,Nat.eq_zero_of_le_zero hz,back_X,back_C,frontMap]

theorem raw_quadratic(H:MvPolynomial (Fin 4) E){b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H):
  ∃e u v:A E,e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   degreeOf 2 u≤2∧degreeOf 2 v≤3 ∧
   frontMap φ e*φ (X 3)^2+frontMap φ u*φ (X 3)+frontMap φ v=0:=by
 have hd:=(lastEquiv_natDegree H).trans h₂
 have he:(lastEquiv H).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr fun ht=>by simp[ht] at hd
 have hdeg (i:ℕ) (hi:i≤2):
   degreeOf 1 ((lastEquiv H).coeff i)+3*i≤7 ∧
   2*degreeOf 2 ((lastEquiv H).coeff i)+3*i≤7:=by
  by_cases hzero:(lastEquiv H).coeff i=0
  · simp[hzero];omega
  exact(lifted_coeff_bounds hb i hzero).2
 have he':=hdeg 2 (by decide)
 have hu:=hdeg 1 (by decide)
 have hv:=hdeg 0 (by decide)
 refine⟨(lastEquiv H).coeff 2,(lastEquiv H).coeff 1,(lastEquiv H).coeff 0,
  he,by omega,by omega,by omega,by omega,?_⟩
 rw[←lift_read φ,Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hφ
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
  finalJet] at hφ
 linear_combination hφ


theorem vertical_identity
  {F:Subfield Φ}(hbase:∀c:E,ι c∈F)
  (hy:φ (X 0)∈F)(h₁:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬ ∀i,IsAlgebraic F (f.coeff i))
  {H:MvPolynomial (Fin 4) E}{b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H)
  (D:Derivation ℤ (A E) (A E))
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (hc:∀a,T (back φ (C a))=back φ (D (C a)))
  (hv:∀i,T (back φ (X i)) =
   back φ (D (X i))+pc (φ (X 2))*back φ (pderiv 1 (X i)))
  (hw:T (pc (φ (X 2)))=pc (φ (X 3)))(hf:T f=0)
  (hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  ∃e u v:A E,e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   let J:=tip D (headP G) (headQ G)
   e*J^2+headQ G*J*u+(headQ G)^3*v=0:=by
 obtain⟨e,a,c,he,ha,hc',hu,hv',heq⟩:=raw_quadratic H hφ h₂ hb
 obtain⟨u,hu'⟩:=back_reduce hd hs hu
 obtain⟨v,hv''⟩:=back_reduce hd hs hv'
 refine⟨e,u,v,he,ha,hc',?_⟩
 let α:=(AdjoinRoot.mk f).comp (back φ)
 let θ:=(AdjoinRoot.mk f).comp (Polynomial.C:Φ →+* Polynomial Φ)
 have ht':=tip_formula D T hc hv hw hf hd hs
 apply back_faithful hbase hy h₁ hinj hm ht
 change α _=0
 have he':α e=θ (frontMap φ e):=by simp only[α,θ,RingHom.comp_apply,back_plain hc']
 have htop:=congrArg θ heq
 simp only[map_add,map_mul,map_pow,map_zero] at htop
 rw[map_add,map_add,map_mul,map_pow,map_mul,map_mul,map_mul,map_pow,hu',hv'',ht',he']
 change θ _*(α _^3*θ _)^2+α _*(α _^3*θ _)*(α _^2*θ _) +
  α _^3*(α _^3*θ _)=0
 linear_combination (α (headQ G))^6*htop

end Aster71.Plane.Quad
end
