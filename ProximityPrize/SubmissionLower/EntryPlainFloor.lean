import ProximityPrize.SubmissionLower.LegacyPart030
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.FrobBound
import Mathlib.RingTheory.Derivation.Basic
import ProximityPrize.SubmissionLower.StationaryFast
import ProximityPrize.SubmissionLower.FrobField
import ProximityPrize.SubmissionLower.FrobeniusTerms
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.FieldTheory.Finite.Basic
import ProximityPrize.SubmissionLower.FrobeniusCost
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.EntryGenericMore
import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.EntryForced
import ProximityPrize.SubmissionLower.EntryProlong
import ProximityPrize.SubmissionLower.EntryThinTable
import ProximityPrize.SubmissionLower.FrobeniusFrame
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finsupp.Basic
import ProximityPrize.SubmissionLower.FrobeniusWeighted
import ProximityPrize.SubmissionLower.EntryFrontGate
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Layers.Frob
section
set_option linter.all false
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]
local notation "R" => MvPolynomial (Fin 4)
local notation "DF" => (Fin 4 →₀ ℕ)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
/-- Taylor expansion in the ith direction, with a fresh univariate variable. -/
private def along(i:Fin 4):R E →+* Polynomial (R E):=
 eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  (fun j=>if j=i then px+pc (MvPolynomial.X j) else pc (MvPolynomial.X j))

private theorem along_no(i:Fin 4)(u:DF)(hu:u i=0)(a:E):
  along i (monomial u a)=pc (monomial u a):=by
 rw[along,eval₂Hom_monomial,monomial_eq,map_mul,RingHom.comp_apply]
 congr 1
 rw[Finsupp.prod,Finsupp.prod,map_prod]
 refine prod_congr rfl fun j hj=> ?_
 have h:j≠i:=by
  rintro rfl
  exact Finsupp.mem_support_iff.mp hj hu
 rw[if_neg h,map_pow]

private theorem along_coeff(i:Fin 4)(n:ℕ)(d:DF)(F:R E):
  ((along i F).coeff n).coeff d =
   F.coeff (d+Finsupp.single i n)*((d i+n).choose n:E):=by
 induction F using MvPolynomial.induction_on' with
 | add F G hF hG=>rw[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hF,hG,MvPolynomial.coeff_add,add_mul]
 | monomial u a=>
  let v:=u.erase i
  have hv:v i=0:=by simp[v]
  have huv:v+Finsupp.single i (u i)=u:=by
   ext j
   by_cases h:j=i<;>simp[v,Finsupp.single_apply,h]
  have hm:monomial u a=monomial v a*(MvPolynomial.X i)^(u i):=by
   rw[←monomial_add_single,huv]
  rw[hm,map_mul,map_pow,along_no i v hv]
  rw[show along i (MvPolynomial.X i:R E)=px+pc (MvPolynomial.X i) by simp[along]]
  rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow,←mul_assoc,
   ←monomial_add_single,←monomial_add_single,huv]
  rw[←map_natCast (MvPolynomial.C:E →+* R E),mul_comm _ (MvPolynomial.C _),coeff_C_mul,
   coeff_monomial,coeff_monomial]
  by_cases ht:u=d+Finsupp.single i n
  · have htn:u i=d i+n:=by rw[ht,Finsupp.add_apply,Finsupp.single_eq_same]
    have he:v+Finsupp.single i (u i-n)=d:=by
     apply add_right_cancel (b:=Finsupp.single i n)
     rw[add_assoc,←Finsupp.single_add,Nat.sub_add_cancel (by omega),huv,←ht]
    rw[if_pos he,if_pos ht,htn,mul_comm]
  rw[if_neg ht,zero_mul]
  by_cases hlo:n≤u i
  · have he:v+Finsupp.single i (u i-n)≠d:=by
     intro he
     apply ht
     rw[←he,add_assoc,←Finsupp.single_add,Nat.sub_add_cancel hlo,huv]
    rw[if_neg he,mul_zero]
  rw[Nat.choose_eq_zero_of_lt (by omega:u i<n),Nat.cast_zero,zero_mul]


private theorem around_along(i:Fin 4)(x:Fin 4→K)(F:R K):
  along i (around x F)=(along i F).map (around x).toRingHom:=by
 induction F using MvPolynomial.induction_on with
 | C a=>simp[around,along]
 | add F G hF hG=>rw[map_add,map_add,hF,hG,map_add,Polynomial.map_add]
 | mul_X F j hF=>
  rw[map_mul,map_mul,hF,map_mul,Polynomial.map_mul]
  congr 1
  by_cases h:j=i
  · subst j
    simp[around,along]
    ring
  · simp[around,along,h]

private theorem along_thick{j n:ℕ}(x:Fin 4→K)(i:Fin 4)(F:R E)
  (hh:MvPolynomial.map (algebraMap E K) F∈thick x (j+n)):
  MvPolynomial.map (algebraMap E K) ((along i F).coeff n)∈thick x j:=by
 have hc:MvPolynomial.map (algebraMap E K) ((along i F).coeff n) =
   (along i (MvPolynomial.map (algebraMap E K) F)).coeff n:=by
  ext d
  rw[MvPolynomial.coeff_map,along_coeff,along_coeff,MvPolynomial.coeff_map,map_mul,map_natCast]
 rw[hc,in_thick]
 intro d hd
 have hv:=congrArg (fun P:Polynomial (R K)=>P.coeff n)
  (around_along i x (MvPolynomial.map (algebraMap E K) F))
 simp only[Polynomial.coeff_map,AlgHom.coe_toRingHom] at hv
 change (along i (around x (MvPolynomial.map (algebraMap E K) F))).coeff n =
   around x ((along i (MvPolynomial.map (algebraMap E K) F)).coeff n) at hv
 rw[←hv,along_coeff,in_thick.mp hh _ (by rw[map_add,Finsupp.degree_single];omega),zero_mul]

private theorem coeff_live{p:ℕ} [Fact p.Prime][CharP E p]{n:ℕ}
  (hp:66<p)(h:p≤n)(hi:n<66*p):
  (n.choose p:E)≠0:=by
 have hpos:0<p:=by omega
 have hq:0<n/p:=Nat.div_pos h hpos
 have hq':n/p<66:=(Nat.div_lt_iff_lt_mul hpos).mpr hi
 have hv:n.choose p≡n/p [MOD p]:=by
  simpa[Nat.div_self hpos] using
   (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=p) (p:=p))
 rw[(CharP.natCast_eq_natCast E p).mpr hv]
 intro hn
 have hb:=(CharP.cast_eq_zero_iff E p _).mp hn
 exact(Nat.le_of_dvd hq hb).not_gt (hq'.trans hp)

private theorem high_coordinate{p:ℕ}{e:DF}
  (hw:65*p≤Finsupp.weight Fin.val e)(ha:Finsupp.weight Fin.val e<66*p):
  ∃i:Fin 4,0< i.val∧p≤e i∧e i<66*p:=by
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_four] at hw ha
 norm_num at hw ha
 by_cases h:p≤e 1
 · exact⟨1,by decide,h,by omega⟩
 by_cases h':p≤e 2
 · exact⟨2,by decide,h',by omega⟩
 exact⟨3,by decide,by omega,by omega⟩


private theorem rem_stable(i:Fin 4)(p:ℕ)(d:DF)(j:Fin 4):
  d j%p=(d+Finsupp.single i p) j%p:=by
 by_cases h:i=j
 · subst j
   simp
 simp[Finsupp.single_apply,h]

/-- A high-weight monomial has an active digit in one of the three
positive-weight coordinates. The corresponding order-p Taylor coefficient
keeps its residue and loses p units of vanishing order. -/
theorem lower_p{p:ℕ} [Fact p.Prime][CharP E p](hp:66<p)
  (x:Fin 4→K){F:MvPolynomial (Fin 4) E}{j:ℕ}
  (hh:MvPolynomial.map (algebraMap E K) F∈thick x (j+p))
  {e:Fin 4 →₀ ℕ}(he:e∈F.support)
  (hw:65*p≤Finsupp.weight Fin.val e)(ha:Finsupp.weight Fin.val e<66*p):
  ∃G:MvPolynomial (Fin 4) E,MvPolynomial.map (algebraMap E K) G∈thick x j ∧
  (∃d∈G.support, ∀i,d i%p=e i%p) ∧
  (∀d∈G.support, ∃t∈F.support,d.degree≤t.degree ∧
   Finsupp.weight Fin.val d+p≤Finsupp.weight Fin.val t∧ ∀i,d i%p=t i%p):=by
 obtain⟨i,hi,hlo,hhi⟩:=high_coordinate hw ha
 refine⟨_,along_thick x i F hh,?_,?_⟩
 · let d:=e-Finsupp.single i p
   have hd:d+Finsupp.single i p=e:=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hlo)
   refine⟨d,mem_support_iff.mpr ?_,fun k=>(rem_stable i p d k).trans (by rw[hd])⟩
   have hdi:d i+p=e i:=by simpa using DFunLike.congr_fun hd i
   rw[along_coeff,hd,hdi]
   exact mul_ne_zero (mem_support_iff.mp he) (coeff_live hp hlo hhi)
 · intro d hd
   rw[mem_support_iff,along_coeff] at hd
   refine⟨d+Finsupp.single i p,mem_support_iff.mpr (left_ne_zero_of_mul hd),?_,?_,rem_stable i p d⟩
   · rw[map_add]
     exact Nat.le_add_right _ _
   rw[map_add,Finsupp.weight_single,smul_eq_mul]
   exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hi) _

end
section
open MvPolynomial Module
variable{E K:Type} [Field E][Field K][Algebra E K]
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
theorem stable_adjoin(δ:Derivation ℤ K K)(s:Set K)
  (ha:∀a:E,δ (algebraMap E K a)∈IntermediateField.adjoin E s)
  (hs:∀a∈s,δ a∈IntermediateField.adjoin E s)
  (z:K)(hz:z∈IntermediateField.adjoin E s):
  δ z∈IntermediateField.adjoin E s:=by
 refine IntermediateField.adjoin_induction E
  (motive:=fun t _=>δ t∈IntermediateField.adjoin E s)
  hs ha ?_ ?_ ?_ hz
 · intro a b _ _ h k
   rw[map_add]
   exact add_mem h k
 · intro a h k
   rw[Derivation.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_mem h) _)) k
 · intro a b ha hb h k
   rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
   exact add_mem (mul_mem ha k) (mul_mem hb h)

theorem point_aligned{q:ℕ} [Fact q.Prime][CharP K q]
  (P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=2)
  (x:Fin 4→K)
  (hx:RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P)
  (hp:∀a:K,a^q∈IntermediateField.adjoin E (Set.range fun i=>x i^q))
  (δ:Derivation ℤ K K)(d:Derivation ℤ E E)
  (hc:∀a:E,δ (algebraMap E K a)=algebraMap E K (d a))
  (h₀:δ (x 0)=x 1)(h₁:δ (x 1)=x 2)(h₂:δ (x 2)=x 3):
  let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
  LinearIndependent B (fun ab:Fin q×Fin q=>x 0^ab.1.val*x 1^ab.2.val):=by
 let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
 have base:∀z∈B,δ z∈B:=by
  apply stable_adjoin
  · intro a
    rw[hc]
    exact B.algebraMap_mem _
  · rintro y ⟨i,rfl⟩
    rw[Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero K q,zero_mul]
    exact B.zero_mem
 let D:=IntermediateField.adjoin B {x 0}
 have up (z) (hz:z∈B):z∈D:=D.algebraMap_mem (⟨z,hz⟩:B)
 have h0:x 0∈D:=IntermediateField.mem_adjoin_simple_self B _
 have hn:x 1∉D:=by
  intro h
  have step:∀z∈D,δ z∈D:=by
   apply stable_adjoin
   · intro a
     exact up _ (base a a.property)
   · intro a ha
     rw[Set.mem_singleton_iff.mp ha,h₀]
     exact h
  have b:x 2∈D:=h₁ ▸ step _ h
  have c:x 3∈D:=h₂ ▸ step _ b
  have hq:q.Prime:=Fact.out
  apply no_pencil (q:=q) (d:=2) Dp hq.pos (by nlinarith [hq.one_lt]) P hd x hx (x 0) (hp _)
  intro i
  fin_cases i
  · exact h0
  · exact h
  · exact b
  · exact c
 apply independent_at x B hp 0 1 _ hn
 intro h
 exact hn (up _ (h₀ ▸ base _ h))

end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Koala73.Geometry Contact.JointSeed
variable{E:Type} [Field E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem point_fast(q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime]
  (hd:(affineHilbertPolynomial P).natDegree=2)
  {d:Derivation ℤ E E}{Q:MvPolynomial (Fin 4) E}
  (hq:pderiv 3 Q∉P)
  (ht:Tangent ((Stationary.fast d Q).differential d) P):
  let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
  ∃x:Fin 4→K,
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P ∧
   (let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
    (∀a:K,a^q∈B)∧LinearIndependent B
     (fun ab:Fin q×Fin q=>x 0^ab.1.val*x 1^ab.2.val)):=by
 let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
 haveI:CharP K q:=charP_of_injective_algebraMap (algebraMap E K).injective q
 obtain⟨x,hx,hr,hp⟩:=generic_point q P
 let φ:=(aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom
 let M:=Stationary.fast d Q
 have hφ:Fractions φ:=hr
 have hker:RingHom.ker φ=P:=hx
 have hu:φ M.D≠0:=by
  intro hh
  apply hq
  rw[←hker,RingHom.mem_ker]
  exact hh
 have ht':Tangent (M.differential d) (RingHom.ker φ):=by rw[hker];exact ht
 obtain⟨D,hD⟩:=hφ.extend ht'
 let δ:=(φ M.D)⁻¹•D
 have he (G:MvPolynomial (Fin 4) E):φ (M.differential d G)=φ M.D*δ (φ G):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ G))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 have hc (a:E):δ (algebraMap E K a)=algebraMap E K (d a):=by
  have fac (b:E):φ (C b)=algebraMap E K b:=aeval_C x b
  rw[←fac,←fac]
  apply mul_left_cancel₀ hu
  rw[←he,Motion.differential,dr_C,map_mul]
 have hv (i:Fin 4) (hi:i<3):δ (x i)=x ⟨i.val+1,by omega⟩:=by
  have fx (j:Fin 4):φ (MvPolynomial.X j)=x j:=aeval_X x j
  apply mul_left_cancel₀ hu
  rw[←fx i,←he,Motion.differential,dr_X]
  change φ (Implicit.W d (after 3) Q 3 i)=φ (pderiv 3 Q)*_
  rw[Implicit.W,if_neg hi.ne,sub_zero,after,dif_pos hi,map_mul,fx]
 exact⟨x,hx,hp,point_aligned P hd x hx hp δ d hc
  (hv 0 Dp) (hv 1 Dp) (hv 2 Dp)⟩

end
section
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]
variable{q:ℕ}{x:Fin 4→K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
private abbrev Index:=Fin 4 →₀ ℕ

private theorem euler_single(i:Fin 4)(e:Index)(w:K):
  «X» i*pderiv i (monomial e w)=monomial e ((e i:K)*w):=by
 rw[pderiv_monomial]
 by_cases h:e i=0
 · simp[h]
 have hh:Finsupp.single i 1≤e:=Finsupp.single_le_iff.mpr (by omega)
 rw[ «X»,monomial_mul,add_tsub_cancel_of_le hh,one_mul,mul_comm]

/-- The falling factorial acts diagonally on monomials by iterating the Euler operator. -/
private def ladder(t:K)(n:ℕ):= ∏j∈range n,(t-(j:K))

private theorem ladder_thick(S:Finset Index)(w:Index→K)(i:Fin 4)
  {n d:ℕ}(h:(∑e∈S,monomial e (w e))∈thick x (n+d)):
  (∑e∈S,monomial e (ladder (e i:K) n*w e))∈thick x d:=by
 induction n generalizing d with
 | zero=>simpa[ladder] using h
 | succ n ih=>
  rw[show n+1+d=n+(d+1) by omega] at h
  have hp:=ih h
  have he:=(thick x d).sub_mem ((thick x d).mul_mem_left («X» i) (partial_thick i hp))
   ((thick x d).mul_mem_left (C (n:K)) (thick_anti x (Nat.le_succ d) hp))
  rw[map_sum,mul_sum,mul_sum,←sum_sub_distrib] at he
  convert he using 1
  refine sum_congr rfl fun e _=> ?_
  rw[euler_single,C_mul_monomial,←map_sub]
  congr 1
  simp only[ladder,prod_range_succ]
  ring

variable[Fact q.Prime][CharP K q]

private theorem same_residue(a b:ℕ):
  (a:K)=(b:K)↔a%q=b%q:=by
 rw[CharP.natCast_eq_natCast K q,Nat.ModEq]

private theorem ladder_ne(r:ℕ):ladder (r:K) (r%q)≠0:=by
 apply Finset.prod_ne_zero_iff.mpr
 intro j hj
 have hlt:=mem_range.mp hj
 apply sub_ne_zero.mpr
 intro he
 have hx:=(same_residue (K:=K) (q:=q) r j).mp he
 rw[Nat.mod_eq_of_lt (hlt.trans (Nat.mod_lt _ (Fact.out:q.Prime).pos))] at hx
 omega

private theorem ladder_low{t n:ℕ}(hl:t%q<n):ladder (t:K) n=0:=by
 unfold ladder
 refine prod_eq_zero (mem_range.mpr hl) (sub_eq_zero.mpr ?_)
 exact(same_residue (K:=K) (q:=q) t (t%q)).mpr (Nat.mod_mod t q).symm

private def rest(i j:Fin 4):Finset (Fin 4):=(univ.erase i).erase j

private theorem in_rest(i:Fin 4):i∈rest 0 1↔i=2∨i=3:=by
 revert i
 decide+kernel

/-- At a maximal sum of the two residues the two falling factorials together
annihilate every other pair of residues. -/
private theorem summit(x:Fin 4→K)
  {H:MvPolynomial (Fin 4) E}{e:Index}
  (hmax:∀t∈H.support,t 2%q+t 3%q≤e 2%q+e 3%q)
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (e 2%q+e 3%q+1)):
  (∑t∈H.support.filter (fun t=> ∀a∈rest 0 1,t a%q=e a%q),
   aeval x (monomial t (H.coeff t)))=0:=by
 let w:=fun t=>algebraMap E K (H.coeff t)
 have h₀:(∑t∈H.support,monomial t (w t))∈thick x (e 2%q+(e 3%q+1)):=by
  have eq:MvPolynomial.map (algebraMap E K) H= ∑t∈H.support,monomial t (w t):=by
   conv_lhs=>rw[H.as_sum,map_sum]
   simp only[map_monomial,w]
  rwa[←eq,←Nat.add_assoc]
 have h₁:=ladder_thick H.support w 2 h₀
 have h₂:=thick_one.mp (ladder_thick _ _ 3 h₁)
 rw[map_sum] at h₂
 apply(mul_eq_zero.mp _).resolve_left
  (mul_ne_zero (ladder_ne (K:=K) (q:=q) (e 3)) (ladder_ne (K:=K) (q:=q) (e 2)))
 rw[sum_filter,mul_sum]
 refine Eq.trans (sum_congr rfl ?_) h₂
 intro t ht
 by_cases h:∀a∈rest 0 1,t a%q=e a%q
 · have ht₂:=(same_residue (K:=K) (q:=q) (t 2) (e 2)).mpr (h 2 (by decide+kernel))
   have ht₃:=(same_residue (K:=K) (q:=q) (t 3) (e 3)).mpr (h 3 (by decide+kernel))
   rw[if_pos h]
   simp only[aeval_monomial,show algebraMap K K=RingHom.id K from rfl,
    RingHom.id_apply,w,ht₂,ht₃]
   ring
 · have hle:t 2%q<e 2%q∨t 3%q<e 3%q:=by
    have:=hmax t ht
    by_contra hn
    apply h
    intro a ha
    rcases (in_rest a).mp ha with rfl|rfl<;>omega
   rw[if_neg h]
   rcases hle with hL|hL<;>simp[ladder_low (K:=K) (q:=q) hL]

private theorem fibers{I:Type} [Fintype I][DecidableEq I](B:IntermediateField E K)
  {A:I→K}(hi:LinearIndependent B A)
  (S:Finset Index)(p:Index→I)(f:Index→K)(c:K)
  (hf:∀e∈S, ∃b:B,f e=c*(b•A (p e)))
  (hs:(∑e∈S,f e)=0)(a:I):
  (∑e∈S.filter (fun e=>p e=a),f e)=0:=by
 classical
 have he (j:I):∃b:B,(∑e∈S.filter (fun e=>p e=j),f e)=c*(b•A j):=by
  let T:=S.filter fun e=>p e=j
  have hb:∀e∈T, ∃b:B,f e=c*(b•A j):=by
   intro e hem
   obtain⟨h₁,h₂⟩:=mem_filter.mp hem
   rw[←h₂]
   exact hf e h₁
  choose! b hb' using hb
  refine⟨∑e∈T,b e,?_⟩
  rw[sum_smul,mul_sum]
  exact sum_congr rfl hb'
 choose b hb using he
 rw[hb]
 by_cases hc:c=0
 · rw[hc,zero_mul]
 have hz:(∑j,b j•A j)=0:=by
  apply(mul_eq_zero.mp _).resolve_left hc
  rw[mul_sum]
  simp_rw [←hb]
  exact(sum_fiberwise S p f).trans hs
 rw[Fintype.linearIndependent_iff.mp hi b hz a,zero_smul,mul_zero]


private theorem term_factor(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)(i j:Fin 4)(hij:i≠j)
  (r:Fin 4→ℕ)(e:Index)(c:E)(he:∀a∈rest i j,e a%q=r a):
  ∃b:B,aeval x (monomial e c) =
   (∏a∈rest i j,x a^r a)*(b•(x i^(e i%q)*x j^(e j%q))):=by
 let b:=algebraMap E K c * ∏a,(x a^q)^(e a/q)
 have hb:b∈B:=B.mul_mem (B.algebraMap_mem c)
  (B.prod_mem fun a _=>pow_mem (hp (x a)) (e a/q))
 refine⟨⟨b,hb⟩,?_⟩
 have hprod:(∏a,x a^e a) =
   (∏a,(x a^q)^(e a/q))*(∏a,x a^(e a%q)):=by
  rw[←prod_mul_distrib]
  refine prod_congr rfl fun a _=> ?_
  rw[←pow_mul,←pow_add,Nat.div_add_mod]
 have hrest:(∏a∈rest i j,x a^(e a%q))= ∏a∈rest i j,x a^r a:=
  prod_congr rfl fun a ha=>by rw[he a ha]
 have hrest':(∏a,x a^(e a%q))=x i^(e i%q)*(x j^(e j%q) *
   (∏a∈rest i j,x a^(e a%q))):=by
  rw[rest,mul_prod_erase _ (fun a=>x a^(e a%q)) (by simp[hij.symm]:j∈univ.erase i),
   mul_prod_erase _ (fun a=>x a^(e a%q)) (mem_univ i)]
 rw[aeval_monomial,Finsupp.prod_pow,hprod,hrest',hrest,IntermediateField.smul_def,smul_eq_mul]
 change _=_*(b*_)
 unfold b
 ac_rfl

theorem upper_vanish(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)
  (hlin:LinearIndependent B (fun a:Fin q×Fin q=>x 0^a.1.val*x 1^a.2.val))
  {H:MvPolynomial (Fin 4) E}{e:Fin 4 →₀ ℕ}
  (hmax:∀t∈H.support,t 2%q+t 3%q≤e 2%q+e 3%q)
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (e 2%q+e 3%q+1)):
  aeval x (block q (fun i=>e i%q) H)=0:=by
 let i:Fin 4:=0
 let j:Fin 4:=1
 have hij:i≠j:=by decide+kernel
 let r:=fun a=>e a%q
 change aeval x (block q r H)=0
 have hpos:0<q:=(Fact.out:q.Prime).pos
 have hr:∀a,r a<q:=fun a=>Nat.mod_lt _ hpos
 unfold block
 rw[map_sum]
 let S:=H.support.filter (fun e=> ∀a∈rest i j,e a%q=r a)
 let p:Index→Fin q×Fin q:=fun e=>
  (⟨e i%q,Nat.mod_lt _ hpos⟩,⟨e j%q,Nat.mod_lt _ hpos⟩)
 let ab:Fin q×Fin q:=(⟨r i,hr i⟩,⟨r j,hr j⟩)
 have hs:H.support.filter (fun e=> ∀a,e a%q=r a) =
   S.filter (fun e=>p e=ab):=by
  ext e
  simp only[S,p,ab,mem_filter,Prod.mk.injEq,Fin.mk.injEq]
  constructor
  · exact fun hu=>⟨⟨hu.1,fun a _=>hu.2 a⟩,hu.2 i,hu.2 j⟩
  · rintro ⟨⟨hm,hr'⟩,hi,hj⟩
    refine⟨hm,fun a=> ?_⟩
    by_cases hai:a=i
    · exact hai.symm ▸ hi
    by_cases haj:a=j
    · exact haj.symm ▸ hj
    exact hr' a (by simp[rest,hai,haj])
 rw[hs]
 refine fibers B hlin S p _ (∏a∈rest i j,x a^r a) ?_ (summit x hmax hh) ab
 intro e hme
 exact term_factor x B hp i j hij r e _ (mem_filter.mp hme).2

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Protocol
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
private theorem weighted_gap{m t n:ℕ}
  (hfee:46180*t<35251999523953530187297928*m^5)
  (hl:midLongSum≤(n:ℚ))
  (hu:m*(n*m^4)≤t):False:=by
 have hn:35251999523953530187297928≤46180*n:=by
  have hh:(35251999523953530187297928:ℚ)/46180≤(n:ℚ):=hl
  rw[div_le_iff₀ (by norm_num),mul_comm] at hh
  exact_mod_cast hh
 exact hfee.not_ge ((Nat.mul_le_mul_right (m^5) hn).trans (by
  rw[show 46180*n*m^5=46180*(m*(n*m^4)) by ring]
  exact Nat.mul_le_mul_left _ hu))

private theorem generic_upper{E:Type} [Field E]
  (q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime](hd:dim P=2)
  {d:Derivation ℤ E E}{Q:MvPolynomial (Fin 4) E}(hq:pderiv 3 Q∉P)
  (htan:Tangent ((Contact.JointSeed.Stationary.fast d Q).differential d) P)
  (finish:∀{L:Type} [Field L][Algebra E L](x:Fin 4→ L),
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] L).toRingHom=P →
   (∀H:MvPolynomial (Fin 4) E, ∀e:Fin 4 →₀ ℕ,
    (∀t∈H.support,t 2%q+t 3%q≤e 2%q+e 3%q) →
    MvPolynomial.map (algebraMap E L) H∈thick x (e 2%q+e 3%q+1) →
    aeval x (block q (fun i=>e i%q) H)=0)→False):False:=by
 let L:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
 letI:CharP L q:=charP_of_injective_ringHom (algebraMap E L).injective q
 obtain⟨x,hx,hboth⟩:=point_fast q P hd hq htan
 let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
 refine finish x hx ?_
 intro H e htop hh
 exact upper_vanish x B hboth.1 hboth.2 htop hh


theorem speed_exit{E J:Type} [Field E][CharP E 2130706433]
  {P:Ideal (MvPolynomial (Fin 4) E)}
  {T S:Finset J}{y:J→Fin 4→E}{B:Box (Fin 4)}
  {s v l r:ℕ}{c:ℚ}{predicate:ℕ→MvPolynomial (Fin 4) E→ Prop}
  (supply:Supply S y 144500 63000 144500 predicate midLongSum)
  (hTS:T⊆S)
  (h:Heavy B P T y s v l c r)(hr:1300≤r)
  (hs:Speeds B l s v)(hb:291≤ s)(hv:50≤v)
  (ht:∀F∈flat.frame E 149 64,(∀z∈T,eval (y z) F=0)→F=0)
  {d:Derivation ℤ E E}{Q:MvPolynomial (Fin 4) E}(hq:pderiv 3 Q∉P)
  (htan:Tangent ((Contact.JointSeed.Stationary.fast d Q).differential d) P)
  (hbnd:46180*(∑e∈gridBox (144504*2201520) (63006*2201520),residuePrice 2130706433 e) <
   35251999523953530187297928*2201520^5):False:=by
 letI:Fact (Nat.Prime 2130706433):=
  ⟨(CharP.char_is_prime_or_zero E 2130706433).resolve_right Dp⟩
 letI:P.IsPrime:=h.prime
 refine generic_upper 2130706433 P h.dim_eq hq htan ?_
 intro L fieldL algL x hx hz
 have sites (F) (hf:F∈P) (z) (hs:z∈T):eval (y z) F=0:=by
  rw[←aeval_eq_eval]
  exact h.sites z hs F hf
 refine weighted_gap hbnd supply.lower ?_
 refine weighted_bound (E:=E) (p:=2130706433) (m:=2201520) (a:=144500) (w:=63000)
  (N:=144500) x Dp ?_ supply.spaces (fun j hj=>(supply.proper j hj).cap) ?_
 · intro j F hF e he
   refine order_price (p:=2130706433) (a:=144504*2201520) (w:=63006*2201520)
    Dp Dp Dp h.prime sites ht hx hz ?_ hF he
   intro G t hh d' he' hw ha
   exact lower_p (p:=2130706433) Dp x hh he' hw ha
 · intro j hj F hF
   have h':=supply.proper j hj
   exact h.thick_generic' hr hs hb hv hx (h'.cap hF) hj (fun z hz=>h'.contact F hF z (hTS hz))

end
end Aster71.Layers.Frob
end
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem thin_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤2234384)(hm:a≤292*m)
  (hb:40000≤b)(hx:b≤7480*a):
  ∃n c k j:ℕ,2*n≤k*123∧k+j≤78500∧j≤45000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 by_cases hhi:800*a≤b
 · by_cases hbig:7500*a≤b
   · exfalso;linarith
   refine⟨4450000,min m 44500,72400,5563,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 44500 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 210000 ⌊11000*b/a⌋₊
 have ht:t≤210000:=min_le_left _ _
 have hta:(t:ℚ)*a≤11000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:190≤(t:ℚ):=by
  have hh:(190:ℚ)≤11000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:190≤210000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 210000 ⌊11000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=210000:=by rw[show t=210000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (11000*b/a))
  rw[show ⌊11000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,32989,45000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · omega
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]


theorem thin_degree_budget:75334*296≤(78500-75334)*7480:=Dp

theorem thin_toll{a b:ℕ}(ha:3*a≤128)(hb:3*b≤3284):
  a*7652+b*292≤2300*296∧a*3284+b*128≤2300*123:=by omega

theorem thin_charge{x y:ℕ}(hx:x≤117768)(hy:y≤75334)
  (hc:x*y+117768<7729500000):
  78500*y+2300*x+117768≤6159580000:=by
 have hd:=Nat.mul_le_mul_left (75334-y) hx
 rw[Nat.sub_mul,Nat.sub_mul] at hd
 have hx':=Nat.mul_le_mul_left 75334 hx
 have hy':=Nat.mul_le_mul_right 117768 hy
 have hr:=Nat.mul_le_mul_right x hy
 rw[Nat.mul_comm y x] at hd hr
 omega

end Aster71.Trace
noncomputable section
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s l:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem tangent_thin[CharP E 2130706433][Infinite E](h:Trace B P T j l s 123 78500)
  (hc:Controlled B D T j s 123)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤292)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤2234384)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤7480*affineDegree I)
  (hs:123≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤292*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  thin_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s 123 L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*123:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*123 by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
open Trace in
theorem Trace.thin_long[CharP E 2130706433](h:Trace B₀ D T j₀ l 296 123 78500)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S 296)(h₂:M.Small B₀.T 123)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75334)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 have hs:123≤296:=by decide
 have hv:25≤123:=by decide
 have hs':=Trace.thin_degree_budget
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ 296 123 H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18830:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega

 have hlen:(78500-75334)*t<2130706433:=by
  have ht₀:t≤37233:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show 78500-75334≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤75334*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((78500-75334)*t) H:=
  h.still hfee ht' (by
   have he:75334*t+(78500-75334)*t=t*78500:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75334≤78500 by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(78500-75334)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(7480:ℚ)*affineDegree G
 · exact h.tangent_thin hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(78500-75334)*t*7480:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right 296 hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75334 296,Nat.mul_right_comm (78500-75334) (7480)] at hbudget
   exact hbudget))
 calc
  _≤(((78500-75334)*t*7480:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((78500-75334)*t:ℕ):ℚ)*((7480:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)


end Aster71
end
noncomputable section
namespace Aster71.Shadow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{b w l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem split_thin[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l 296 123)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:b≤292)(hw:w≤128)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B 296 123 L 2300 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:Tariff B 296 123 (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 2300:=by
  have ha':3*(roll E 3 Q).natDegree≤128:=by omega
  have hb':3*(roll E 3 F).natDegree≤3284:=by omega
  refine⟨?_,?_⟩
  · rw[he.first]
    exact charge (WeightCap.of_total (hl.ordinary.trans hb)) (WeightCap.of_total hF') hn
     (dvd_refl _) (Trace.thin_toll ha' hb').1
  · rw[he.second]
    exact charge (hq'.mono hw) hfw hn (dvd_refl _) (Trace.thin_toll ha' hb').2
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤2300*123:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem thin_scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:v=123)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*251*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 subst v
 have hh:(270000000:ℚ)*251≤(c+1:ℚ)*r*123^2:=
  calc
   _≤(95000:ℚ)*49000*123^2:=by norm_num
   _≤_:=mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only[hc']) hr' (by norm_num) (by positivity)) (by norm_num)
 calc
  _=270000000*251*(L*q^2):=by ring
  _≤((c+1:ℚ)*r*123^2)*(L*q^2):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem CoupledStable.thinclosed{limit:ℕ}(h:CoupledStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:v₀=123)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*251*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*251*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply thin_scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Trace.thin_closed(h:Trace B₀ D T j₀ l s v₀ (78500))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 251)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:77250≤78500:=by decide
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(78500) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) Dp hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<78500:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤78500 by norm_num)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]

end
end Aster71
end
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem thin_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6159462232/(l:ℚ)^2 ∧
  (78500/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2300/l)≤6159462232/(l:ℚ)^2 ∧
  6159462232/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6159580000/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:78500*(r.surface:ℚ)+2300*(r.c+1:ℚ)+117768≤6159580000:=by
  exact_mod_cast thin_charge hc hm hprod
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

end Aster71.Trace
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Trace.thin_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 296 123)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*123≤B₀.a)
  (h₀:M.value=0)
  (hπ:Parallel d G M (scalarMotion d R))
  (hD:M.differential d M.D-M.D*M.R∈G)
  (hsmall:(scalarMotion d R).Small B₀.T 251)
  (hregS:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S 296)(h₂:M.Small B₀.T 123)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 (78500/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l 296 123 78500:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hregS y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.thin_long hj h₀ hreg' h₁ h₂ hr (by omega) hmax hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheckM
 have hmD:M.D∉D:=fun hd=>(hreg y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have hsD:(scalarMotion d R).D∉D:=fun hd=>
  (hregS y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have htS:=hπ.tangent hprime hle hmD hc'
 obtain⟨hb,hx,_⟩:=hr.bounds
 have hsC:=(hπ.coupled_check hprime hle hmD hsD hc' hD (Aster71.scalar_rate d R)
  h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
  (y:=r.x) (n:=n) (by omega) (by omega)).mp hc
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.thin_closed hj (hle hR) hrd (fun z hz=>hregS z (hY hz)) hsmall htS hsC
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')

end
section
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
theorem Trace.thin_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 296 123)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*123≤B₀.a)
  (h₀:M.value=0)
  (h₁:M.Small B₀.S 296)(h₂:M.Small B₀.T 123)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hh:Heavy B₀ G T j₀ 296 123 l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤292)(hw:w₀≤128)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤251)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6159462232/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hs₁:(scalarMotion d R).Small B₀.S 582:=by
  rw[he.first]
  exact hLaw.first Dp (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 251:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.coupled_implies_tangent he (p:=2130706433) Dp Dp
  hLaw (Motion.controlled h₁ h₂ hm) hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hπ:=hh.coupled_parallel he Dp h₁ hs₁ hm hreg'
 have hD:=hh.coupled_rate he Dp h₁ hm
 have hdm:M.D∉G:=by
  intro h'
  have hun:(1:MvPolynomial Coord E)∈G:=by
   refine hh.contains (he.ordinary_charge _) (t:=1) Dp (by simp) ?_
   intro z hz
   exact False.elim ((hm z hz).unit (by rw[←aeval_eq_eval];exact hh.sites z hz _ h'))
  exact hh.prime.one_notMem hun
 have hds:(scalarMotion d R).D∉G:=hh.prime.mul_notMem hR' hR'
 have htS:=hπ.tangent hh.prime (le_refl G) hdm ht
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 296 123 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.thinclosed Dp hι hd' hchar hr hn hn' rfl hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₁,hx,_⟩:=hr.bounds
 have hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun hz=>hcheck
  ((hπ.coupled_check hh.prime (le_refl G) hdm hds ht hD (Aster71.scalar_rate d R)
   h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
   (y:=r.x) (n:=n) (by omega) (by omega)).mp hz)
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_thin hh.prime hh.dim_eq hR hR' htS he
  hU hi hu hb' hw hV hVd hVw hU' hmem
 have hgd:affineDegree G≤2234384:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:292*7652≤2234384)
 have hpd:=active_partial (hdeg.trans_lt (by decide:292<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hm z (hy hz)
 have hyc:=Trace.thin_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ hπ hD hs₂ (fun z hz=>hreg' z (hy hz)) hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd hdeg hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheckM hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (thin_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 296 123 l (78500/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.thin_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 296 123)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*123≤B₀.a)
  (h₀:M.value=0)
  (hsmall₁:M.Small (fun _=>1) 296)(hsmall₂:M.Small Fin.val 123)
  (hMotion:∀z∈T,M.Regular d (j₀ z))
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤125)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6159580000/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.thin_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have h₁:M.Small B₀.S 296:=by rw[he.first];exact hsmall₁
 have h₂:M.Small B₀.T 123:=by rw[he.second];exact hsmall₂
 have hon:=M.onCurve (fun z hz=>hMotion z (hW hz))
  (by rw[h₀];exact hj.init) hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj he.pos
  h₁ h₂ he.horizontal he.vertical
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  refine(hon.mid_all hr (by omega) (by omega) ?_).mono ?_
  · simpa only[Motion.flow,eval_X,h₀] using hj.values
  · exact div_le_div_of_nonneg_right (by linarith:(r.c:ℚ)≤r.c+1) (by positivity)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6159462232/(l:ℚ)^2≤6159580000/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 296 123 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤251:=by omega
 have hallow:Allowed (B₀.chart E) (pderiv 3 R) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B₀.power (a:=296) (b:=123) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second,one_mul]
    exact(hf.index.pd 3).mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 296 123 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.thin_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' (by omega) hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
end
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Heavy.thin_scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:26000<p)(hr:30000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤292)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧Tariff B s v F 1000∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:Still D P 26000 H:=
  h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfee,hfv⟩:=haux Q hq hq' hd hq₁
 have t:Still D P 26000 F:=
  h.still hfee (t:=1) Dp (by omega)
   (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hfv z hz)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤292:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem Heavy.thin_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:26000<p)
  (hr:30000≤ m)
  (hQ:Law Q 3 b w)
  (hc:Controlled B (M.differential d) T j s v)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤292)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤292)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧Tariff B s v F 1000 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.thin_scalar_tangent hs hc hp hr hH hH' (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hfee,hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hfee,hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  (hs.ordinary_charge R).mono (by omega),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {d:Derivation ℤ E E}{P:Ideal (MvPolynomial Coord E)}
 {T:Finset K}{y:K→ Coord→E}{B:Box Coord}{b w v l:ℕ}{c:ℚ}
 {H Q R:MvPolynomial Coord E}{x:Coord→E}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem Heavy.thin_control(h:Heavy B P T y 296 v l c 30000)
  (he:Speeds B l 296 v)(hj:∀z∈T,Aligned d (y z) 3)
  (hq:Q∈P)(hb:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q):
  Controlled B ((Stationary.fast d Q).differential d) T y 296 v:=by
 have h₁:(Stationary.fast d Q).Small B.S 296:=by
  rw[he.first]
  exact Stationary.ordinary d hb Dp Dp
 have h₂:(Stationary.fast d Q).Small B.T v:=by
  rw[he.second]
  exact Stationary.index d hw (by have:=he.index;omega)
 refine⟨fun {_ _} hf=>⟨h₁.growth hf.first,h₂.growth hf.second⟩,?_⟩
 intro z hz
 exact Tangent.thickened ((hj z hz).unscaled
  (Q:=Q) (by rw[←aeval_eq_eval];exact h.sites z hz Q hq)) 1


theorem Heavy.thin_tangent(h:Heavy B P T y 296 123 l c 30000)
  (he:Speeds B l 296 123)(hj:∀z∈T,Aligned d (y z) 3)
  (hH:H∈P)(hp:Prime H)
  (hL:Law H 3 b w)(hi:3∈H.vars)(hb:b≤292)(hw:w≤125)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧WeightCap Fin.val 3284 F ∧
   ∀z∈T,eval (y z) F=0):
  ∃Q:MvPolynomial Coord E,Q∈P∧pderiv 3 Q∉P ∧
   Tangent ((Stationary.fast d Q).differential d) P:=by
 obtain⟨Q,a,hQ,ha,hder,hq,h₃⟩:=h.full he hj (by omega) hL hi
  (by omega:b<2130706433) hH
 have hm:=h.thin_control he hj hq (hQ.ordinary.trans hb) (hQ.index.mono (by omega))
 refine⟨Q,hq,h₃,h.thin_implies_tangent he (p:=2130706433) Dp Dp
  hQ hm hq h₃ hb hH hp (hL.ordinary.trans hb) ?_⟩
 obtain⟨V,hV,hVd,hVw,hVz⟩:=haux
 refine⟨V,hV,hVd,?_,hVz⟩
 constructor
 · rw[he.first]
   exact(WeightCap.of_total hVd).mono Dp
 rw[he.second]
 exact hVw.mono Dp

end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Contact.JointSeed
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l w:ℕ}{H Q:MvPolynomial Coord E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T:Finset K}{B:Box Coord}{r:MidRate}{b:f.MidBasis}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
/-- Prolong an equation from an earlier jet through the third jet. The last
prolongation is linear in the new variable, preserving the rate exactly. -/
theorem JetData.thin_law(hj:JetData f ι u d j T 3 n)
  (hQ:Law Q i 292 w)(hi:i<3)(hw:w-i.val≤64)
  (hv:∀z∈T,eval (j z) Q=0):
  ∃F:MvPolynomial Coord E,F.totalDegree≤292∧WeightCap Fin.val 67 F ∧
   pderiv 3 F=pderiv i Q∧pderiv 3 (pderiv 3 F)=0 ∧
   ∀z∈T,eval (j z) F=0:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a 292 (w+1):=hQ.next (follows ha)
  have hF':pderiv a F=pderiv i Q:=prolong_pd d hQ.upper ha
  have hz (z:K) (hz:z∈T):eval (j z) F=0:=
   prolong_value hQ.upper (follows ha) ((hj.aligned z hz).sub (by omega)) (hv z hz)
  by_cases e:a=3
  · rw[e] at hF'
    exact⟨F,hF.ordinary,hF.index.mono (by omega),hF',
     by rw[hF'];exact(active_pd (j:=i) hQ.upper).silent hi,hz⟩
  obtain⟨G,hg,hw',hs,hs',hv'⟩:=
   ih (3-a.val) (by omega) hF (by omega) (by omega) hz rfl
  exact⟨G,hg,hw',hs.trans hF',hs',hv'⟩


end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers Contact.JointSeed
open scoped Classical Pointwise
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {n m i j:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "Coord" => Fin 4
variable{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
 {r:MidRate}{l:ℕ}{κ₀:K →+* k}
 {T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 {U V:MvPolynomial Coord E}{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
/-- A prime component on which all local motions vanish. In the surface
case every curve still satisfies its bound, so Heavy.contains applies. -/
structure ThinStop(H:MvPolynomial Coord E) (d:Derivation ℤ E E)
  (T:Finset K)(y:K→ Coord→E)(B:Box Coord)(l c:ℕ)
  (P:Ideal (MvPolynomial Coord E)):Prop where
 contains:H∈P
 prime:P.IsPrime

 charge:
  (Trace B P (incident P T y) y l 296 123 194000 ∧
   ∀F∈flat.frame E 228 99,(∀z∈incident P T y,eval (y z) F=0)→F=0) ∨
  (Heavy B P (incident P T y) y 296 123 l (194000/(l:ℚ)) 30000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6160000000/(l:ℚ)^2)*coeff (B.chart E) P 2) ∧
   (∃Q:MvPolynomial Coord E,Q∈P∧pderiv 3 Q∉P ∧
    Tangent ((Stationary.fast d Q).differential d) P) ∧
   ∀F∈flat.frame E 149 64,(∀z∈incident P T y,eval (y z) F=0)→F=0)

theorem JetData.thin_curve
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 296 123)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hlo:120≤l)
  (ht:∀P, ¬ ThinStop U d T j₀ B₀ l r.c P):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 1 (194000/(l:ℚ)):=by
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 rw[←load_incident]
 by_contra hbad
 have hh:Trace B₀ P W j₀ l 296 123 194000:=
  ⟨hp,hd,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hbad⟩
 apply ht P
 refine⟨hP (Ideal.mem_span_singleton_self U),hp,Or.inl ⟨hh,?_⟩⟩
 intro Q hQ hv
 by_contra hne
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hQ
 have hdQ:=total_of_cap hQ.1
 have hm:Q∈P:=hh.contains (he.ordinary_charge _) (t:=1) Dp
  (by omega) (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hv z hz))
 let i:=Q.vars.max' (has_variable hp.ne_top hm hne)
 have hi:i∈Q.vars:=max'_mem _ _
 have law:Law Q i 228 99:=⟨hdQ,hQ.2,fun _ hz=>le_max' _ _ hz⟩
 let m:=l*123/199
 have hm₀:0< m:=by unfold m;omega
 have hscale:Speeds B₀ m 454 199:=by
  refine⟨he.first,he.second,hm₀,by decide,by decide,?_,?_⟩
  · exact(show m*454≤l*296 by unfold m;omega).trans he.horizontal
  exact(show m*199≤l*123 by unfold m;omega).trans he.vertical
 have hcurve:=(hj.sub (show W⊆W from fun _ hz=>hz) (show i≤3 from Fin.le_last i)).mid_curve law hi
  (by decide:228<2130706433) hscale Dp (by omega) hr hn
  (by unfold m;omega) P ((Ideal.span_singleton_le_iff_mem _).mpr hm) hp hd
 have hrate:((r.c:ℚ)+1)/m≤194000/l:=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have hc:r.c+1≤117768:=by have:=hr.tight;omega
  exact_mod_cast (Nat.mul_le_mul_right l hc).trans (show 117768*l≤194000*m by unfold m;omega)
 exact hbad (cap_mono hcurve (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hrate (coeff_nonneg hd.le)))

theorem JetData.thin_surface
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hw:Speeds B₀ l 296 123)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*123≤B₀.a)
  (hlo:120≤l)(ht:∀P, ¬ ThinStop U d T j₀ B₀ l r.c P)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤125)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6160000000/(l:ℚ)^2):=by
 have hv:l*123≤B₀.a:=(Nat.mul_le_mul_left l (by decide:123≤296)).trans hw.horizontal
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hcur:=((hjet.thin_curve hw hr (by omega) (by omega) hlo ht).sub hW).restrict hP

 by_contra hbad
 apply ht P
 have hh:Heavy B₀ P W j₀ 296 123 l (194000/(l:ℚ)) 30000:=by
  refine⟨hp,hd,fun _ hz=>(mem_incident.mp hz).2,hw.pos,hw.horizontal,
   hw.vertical,by positivity,hcur,?_⟩
  intro hgood
  apply hbad
  rw[←load_incident]
  have hfee:(194000/(l:ℚ))*(30000/l)≤6160000000/(l:ℚ)^2:=by
   rw[div_mul_div_comm,pow_two]
   exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact cap_mono hgood (fun _=>le_rfl)
   (mul_le_mul_of_nonneg_right hfee (coeff_nonneg hd.le))
 have hiU:=hP (Ideal.mem_span_singleton_self U)
 refine⟨hiU,hp,Or.inr ⟨hh,hbad,?_,?_⟩⟩
 · exact hh.thin_tangent hw hj.aligned hiU hq hu hi hb' hw'
    ⟨V,hV,hVd,hVw,fun z hz=>hVz z (hW hz)⟩
 intro F hF hvan
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hF
 induction F using WellFounded.induction (measure totalDegree).wf with
 | h F ih=>
  have hdeg:=total_of_cap hF.1
  by_cases hiF:3∈F.vars
  · have hder:=active_partial (hdeg.trans_lt (by decide:149<2130706433)) hiF
    have hlt:=partial_degree _ hder
    have hnot:pderiv 3 F∉P:=by
     intro hmem
     refine hder (ih _ (show(pderiv 3 F).totalDegree<F.totalDegree by omega)
      ⟨(hF.1.pd 3).mono (Nat.sub_le ..),(hF.2.pd 3).mono (Nat.sub_le ..)⟩ ?_)
     intro z hz
     rw[←aeval_eq_eval]
     exact(mem_incident.mp hz).2 _ hmem
    have hL:Law F 3 149 64:=⟨hdeg,hF.2,fun _ _=>by omega⟩
    apply False.elim
    apply hbad
    rw[←load_incident]
    have hmore:6159580000/(l:ℚ)^2+(194000/(l:ℚ))*(1/l)≤6160000000/(l:ℚ)^2:=by
     have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
     rw[pow_two,div_mul_div_comm,←add_div]
     exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hmore (coeff_nonneg hd.le))
    refine hcur.discard (d:=2) (by positivity) Dp le_rfl hp hd hnot
     (hL.allowed hw Dp Dp) ?_
    let S:=W.filter fun z=>eval (j₀ z) (pderiv 3 F)≠0
    have hs:S⊆W:=filter_subset _ _
    have hrF (z:K) (hz:z∈S):(scalarMotion d F).Regular d (j₀ z):=
     (hj.aligned z (hs hz)).full_regular (hvan z (hs hz)) (mem_filter.mp hz).2
    exact(hj.sub hs (le_refl 3)).thin_reduced (M:=scalarMotion d F) hw hι hd' hchar hr
     hn hn' hmax hl h3 hv rfl (hL.first Dp Dp)
     (hL.second Dp) hrF hu hi hb' hw' hq hU hu'
     ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

  by_contra hnF
  have hmF:F∈P:=hh.contains (hw.ordinary_charge F) (t:=1) Dp
   (by omega) (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hvan z hz))
  let i:=F.vars.max' (has_variable hp.ne_top hmF hnF)
  have hi':i∈F.vars:=max'_mem _ _
  have h3':i<3:=lt_of_le_of_ne (Fin.le_last i) (fun h=>hiF (h ▸ hi'))
  have hder:=active_partial (hdeg.trans_lt (by decide:149<2130706433)) hi'
  have hlt:=partial_degree _ hder
  have hnot:pderiv i F∉P:=by
   intro hmem
   refine hder (ih _ (show(pderiv i F).totalDegree<F.totalDegree by omega)
    ⟨(hF.1.pd i).mono (Nat.sub_le ..),(hF.2.pd i).mono (Nat.sub_le ..)⟩ ?_)
   intro z hz
   rw[←aeval_eq_eval]
   exact(mem_incident.mp hz).2 _ hmem
  have hL:Law F i 292 64:=⟨hdeg.trans Dp,hF.2,fun _ hi=>le_max' _ _ hi⟩
  obtain⟨G,hGd,hGw,hge,hee,hgz⟩:=hj.thin_law hL h3' (by omega) hvan
  have hg:pderiv 3 G∉P:=by rwa[hge]
  have hall:Allowed (B₀.chart E) (pderiv 3 G) (1/(l:ℚ)):=by
   rw[hge]
   have hpos:=hw.pos
   refine⟨l,1,hpos,B₀.power (a:=296) (b:=123) ?_ ?_ hw.horizontal hw.vertical,?_⟩
   · rw[hw.first,one_mul]
     exact((WeightCap.of_total hL.ordinary).pd i).mono Dp
   · rw[hw.second,one_mul]
     exact(hL.index.pd i).mono (by omega)
   rw[Nat.cast_one,mul_one_div,div_self (by positivity)]

  let S:=W.filter fun z=>eval (j₀ z) (pderiv 3 G)≠0
  have hs:S⊆W:=filter_subset _ _
  have hrG (z:K) (hz:z∈S):(Stationary.fast d G).Regular d (j₀ z):=
   Stationary.regular (hj.aligned z (hs hz)) (hgz z (hs hz)) (mem_filter.mp hz).2
    (by rw[hee,map_zero])
  apply hbad
  rw[←load_incident]
  have hmore:6159580000/(l:ℚ)^2+(194000/(l:ℚ))*(1/l)≤6160000000/(l:ℚ)^2:=by
   rw[pow_two,div_mul_div_comm,←add_div]
   exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hmore (coeff_nonneg hd.le))
  refine hcur.discard (d:=2) (by positivity) Dp le_rfl hp hd hg hall ?_
  exact(hj.sub hs (le_refl 3)).thin_reduced (M:=Stationary.fast d G) hw hι hd' hchar hr hn hn'
   hmax hl h3 hv rfl (Stationary.ordinary d hGd Dp Dp)
   (Stationary.index d hGw Dp) hrG hu hi hb' hw' hq hU hu'
   ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

end
end Aster71
end
noncomputable section
namespace Aster71.Layers
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def ThinClear(g:MidConcrete k f y)(H:MvPolynomial Coord E)(T:Finset K)
  (b u:ℕ):Prop:=
 ∀{B:Box Coord} {l:ℕ} {s:ℚ},ThinGauge B b u l s →
  ∀P, ¬ ThinStop H g.d T y B l g.rate.c P

theorem Incidence.thin_clear_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤102)
  (ht:ThinClear g H T b u)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:ThinLicensed 144500 63000 b u r t z n 6160000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine ThinLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 296 123:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.thin_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hg.enlarged (ht hg) hmodel.law hi hb (by omega) h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS

theorem Incidence.thin_clear(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤102)
  (ht:ThinClear g H T b u)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:ThinLicensed 144500 63000 b u r t z n 6160000000 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.thin_clear_aux g hp hd ha hR hm h₀ hi hb hu ht
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Incidence.thin_clear_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)(h₁:b≤thinTop u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤102)
  (ht:ThinClear g H T b u)

  : T.card<thinAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=thinTable h₀ hu h₁ hindex
 have hn:0<thinAllowance u:=by
  unfold thinAllowance
  omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.thin_clear g prior (by simp) ha hR hm hn hi hb hu ht hs he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.thin_stop(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H)(h₁:Raw.index H≤102):
  ∃(B:Box Coord) (l:ℕ) (s:ℚ) (P:Ideal (MvPolynomial Coord E)),
   ThinGauge B H.totalDegree (Raw.index H) l s ∧
    ThinStop (toE H) g.d (hits f jets H) jets B l g.rate.c P:=by
 by_contra hn
 have ht:ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=
  fun {B l s} hg P hp=>hn ⟨B,l,s,P,hg,hp⟩
 have hc:=a.incidence.thin_clear_table g (a.access_all g fit) a.box le_rfl hu a.degree
  a.active a.degree h₁ ht
 apply a.many.not_ge
 refine hc.le.trans ?_
 exact le_rfl

end Aster71.Contact.Entry
end
namespace Aster71.Layers.Frob
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
private abbrev Powers:=Fin 4 →₀ ℕ
private abbrev Cells:=Σ _:ℕ,Σ _:ℕ,ℕ
private abbrev Parts:=ℕ×ℕ×ℕ×ℕ

private def cells:Finset Cells:=
 (range 22).sigma fun j=>
  (range ((65-3*j)/2+1)).sigma fun i=>range (65-3*j-2*i+1)

private theorem cells_card:cells.card=8921:=by
 simp only[cells,Finset.card_sigma,Finset.card_range]
 decide+kernel

private def smallParts(a:ℕ):Finset Parts:=
 range (a+1) ×ˢ (range (2130706433/10+1) ×ˢ
  (range (2130706433/20+1) ×ˢ range (2130706433/30+1)))

private def kind(e:Powers):Cells×Parts:=
 (⟨e 3/2130706433,⟨e 2/2130706433,e 1/2130706433⟩⟩,
  (e 0,e 1%2130706433,e 2%2130706433,e 3%2130706433))

private theorem kind_injective:Function.Injective kind:=by
 intro e f h
 ext i
 fin_cases i
 · exact congrArg (fun x:Cells×Parts=>x.2.1) h
 · have hq:=congrArg (fun x:Cells×Parts=>x.1.2.2) h
   have hr:=congrArg (fun x:Cells×Parts=>x.2.2.1) h
   change e 1/2130706433=f 1/2130706433 at hq
   change e 1%2130706433=f 1%2130706433 at hr
   change e 1=f 1
   rw[←Nat.div_add_mod (e 1) 2130706433,←Nat.div_add_mod (f 1) 2130706433,hq,hr]
 · have hq:=congrArg (fun x:Cells×Parts=>x.1.2.1) h
   have hr:=congrArg (fun x:Cells×Parts=>x.2.2.2.1) h
   change e 2/2130706433=f 2/2130706433 at hq
   change e 2%2130706433=f 2%2130706433 at hr
   change e 2=f 2
   rw[←Nat.div_add_mod (e 2) 2130706433,←Nat.div_add_mod (f 2) 2130706433,hq,hr]
 · have hq:=congrArg (fun x:Cells×Parts=>x.1.1) h
   have hr:=congrArg (fun x:Cells×Parts=>x.2.2.2.2) h
   change e 3/2130706433=f 3/2130706433 at hq
   change e 3%2130706433=f 3%2130706433 at hr
   change e 3=f 3
   rw[←Nat.div_add_mod (e 3) 2130706433,←Nat.div_add_mod (f 3) 2130706433,hq,hr]

private theorem kind_mem{a:ℕ}{e:Powers}(h₀:e 0≤a)
  (hW:e 1+2*e 2+3*e 3≤63006*2201520)
  (hR:10*(e 1%2130706433+2*(e 2%2130706433)+3*(e 3%2130706433))<2130706433):
  kind e∈cells ×ˢ smallParts a:=by
 rw[Finset.mem_product]
 constructor
 · have h₁:=Nat.div_mul_le_self (e 1) 2130706433
   have h₂:=Nat.div_mul_le_self (e 2) 2130706433
   have h₃:=Nat.div_mul_le_self (e 3) 2130706433
   have hq:e 1/2130706433+2*(e 2/2130706433)+3*(e 3/2130706433)≤65:=by omega
   simp only[kind,cells,mem_sigma,mem_range]
   exact⟨by omega,by omega,by omega⟩
 · simp only[kind,smallParts,mem_product,mem_range]
   exact⟨by omega,by omega,by omega,by omega⟩

private theorem count_tight(S:Finset Powers)(a:ℕ)
  (hS:∀e∈S,e 0≤a∧e 1+2*e 2+3*e 3≤63006*2201520)
  (hR:∀e∈S,10*(e 1%2130706433+2*(e 2%2130706433)+3*(e 3%2130706433))<2130706433):
  S.card≤8921*(a+1)*(2130706433/10+1)*(2130706433/20+1)*(2130706433/30+1):=by
 have h:=Finset.card_le_card_of_injOn kind (t:=cells ×ˢ smallParts a)
  (fun e he=>kind_mem (hS e he).1 (hS e he).2 (hR e he)) kind_injective.injOn
 simpa only[smallParts,card_product,cells_card,card_range,mul_assoc] using h

theorem bad_card:
  ((gridBox (144504*2201520) (63006*2201520)).filter
   (fun e=>10*(e 1%2130706433+2*(e 2%2130706433)+3*(e 3%2130706433))<2130706433)).card ≤
   10000*(144504*2201520+1)*(2130706433/10+1)*(2130706433/20+1)*(2130706433/30+1):=by
 refine(count_tight _ (144504*2201520) (fun e he=> ?_) (fun e he=>(mem_filter.mp he).2)).trans ?_
 · obtain⟨hd,hw⟩:=gridBox_mem.mp (mem_filter.mp he).1
   rw[Contact.deg_eq] at hd
   have hs:Finsupp.weight Fin.val e=e 1+2*e 2+3*e 3:=Contact.ord_eq e
   rw[hs] at hw
   exact⟨by omega,hw⟩
 · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide:(8921:ℕ)≤10000))))

end Aster71.Layers.Frob
noncomputable section
namespace Aster71.Layers.Frob.Bands
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
abbrev Ex:=Fin 4 →₀ ℕ
variable{S:Finset Ex}{i:Fin 4}{p q r d:ℕ}

private lemma rem_at(h:q*p+r≤d)(h':d<q*p+p):
  d%p+q*p=d:=by
 have he:d=d-q*p+q*p:=by omega
 rw[he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

private theorem mid_sum(S:Finset Ex)(i:Fin 4)(p q r d:ℕ)
  (hd:r+d≤p)
  (h:∀e∈S,q*p+r≤e i∧e i<q*p+r+d)
  (hdown:∀e∈S, ∀z≤e,q*p+r≤z i→z∈S):
  2*(∑e∈S,e i%p)≤(2*r+d-1)*S.card:=by
 let L:=2*r+d-1
 let f (e:Ex):=2*(e i%p)-L
 let g (e:Ex):=L-2*(e i%p)
 let R (e:Ex):=e-Finsupp.single i (f e)
 let T:=S.filter fun e=>L<2*(e i%p)
 have aux (e:Ex) (he:e∈T):
   R e∈S∧f e=g (R e)∧R e+Finsupp.single i (f e)=e:=by
  obtain⟨he,hh⟩:=mem_filter.mp he
  obtain⟨ha,hb⟩:=h e he
  have hr:=rem_at ha (by omega)
  have hf:f e≤e i:=by unfold f L;unfold L at hh;omega
  have h₁:Finsupp.single i (f e)≤e:=Finsupp.single_le_iff.mpr hf
  have h₂:R e≤e:=tsub_le_self
  have h₃:R e i=e i-f e:=by simp[R]
  have h₄:q*p+r≤R e i:=by unfold f L at h₃;unfold L at hh;omega
  have hr':=rem_at h₄ (by have:=h₂ i;omega)
  refine⟨hdown e he _ h₂ h₄,?_,tsub_add_cancel_of_le h₁⟩
  unfold g f L
  unfold f L at h₃
  unfold L at hh
  omega
 have hi:Set.InjOn R (T:Set Ex):=by
  intro e he z hz hez
  have hh:=(aux e he).2.2
  have hh':=(aux z hz).2.2
  rw[(aux e he).2.1,hez,←(aux z hz).2.1] at hh
  exact hh.symm.trans hh'
 have ho:T.image R⊆S:=by
  intro z hz
  obtain⟨e,he,rfl⟩:=mem_image.mp hz
  exact(aux e he).1
 have hs: ∑e∈S,f e≤ ∑e∈S,g e:=calc
  _= ∑e∈T,f e:=(sum_subset (filter_subset _ _) fun e he hne=>
    Nat.sub_eq_zero_of_le (le_of_not_gt fun hh=>hne (mem_filter.mpr ⟨he,hh⟩))).symm
  _= ∑e∈T,g (R e):=sum_congr rfl fun e he=>(aux e he).2.1
  _= ∑e∈T.image R,g e:=(sum_image hi).symm
  _≤ ∑e∈S,g e:=sum_le_sum_of_subset_of_nonneg ho fun _ _ _=>Nat.zero_le _
 have he:2*(∑e∈S,e i%p) + ∑e∈S,g e =
   (∑e∈S,f e)+L*S.card:=by
  have hc:L*S.card= ∑_e∈S,L:=by rw[sum_const,smul_eq_mul,mul_comm]
  rw[mul_sum,←sum_add_distrib,hc,←sum_add_distrib]
  exact sum_congr rfl (fun e _=>by unfold f g;omega)
 change _≤L*S.card
 omega


def tailSum(S:Finset Ex)(i:Fin 4)(p a:ℕ):=
 ∑e∈S.filter (fun e=>a≤e i),e i%p

variable{cut:ℕ→ℕ}

theorem one_strip(hs:∀e∈S, ∀z≤e,z∈S)
  (hc:∀a,cut a=(S.filter (fun e=>a≤e i)).card)
  (p q r d:ℕ)(hd:r+d≤p):
  2*tailSum S i p (q*p+r) ≤
  (2*r+d-1)*(cut (q*p+r)-cut (q*p+r+d))+2*tailSum S i p (q*p+r+d):=by
 let T:=S.filter fun e=>q*p+r≤e i
 let U:=T.filter fun e=>e i<q*p+r+d
 have hi:T.filter (fun e=> ¬ e i<q*p+r+d) =
   S.filter (fun e=>q*p+r+d≤e i):=by
  ext e
  simp only[T,mem_filter]
  constructor
  · rintro ⟨⟨he,_⟩,h⟩
    exact⟨he,by omega⟩
  rintro ⟨he,h⟩
  exact⟨⟨he,by omega⟩,by omega⟩
 have hcard:cut (q*p+r)-cut (q*p+r+d)=U.card:=by
  rw[hc,hc,←hi]
  change T.card-_=_
  have hh:=card_filter_add_card_filter_not (s:=T) (fun e=>e i<q*p+r+d)
  unfold U
  omega
 have he:tailSum S i p (q*p+r) =
   (∑e∈U,e i%p)+tailSum S i p (q*p+r+d):=by
  unfold tailSum U
  rw[←hi,sum_filter_add_sum_filter_not]
 rw[he,mul_add,hcard]
 refine Nat.add_le_add_right (mid_sum U i p q r d hd ?_ ?_) _
 · intro e he
   obtain⟨he,h⟩:=mem_filter.mp he
   exact⟨(mem_filter.mp he).2,h⟩
 intro e he z hz h
 obtain⟨he,h'⟩:=mem_filter.mp he
 exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs e (mem_filter.mp he).1 z hz,h⟩,
  (hz i).trans_lt h'⟩


def strips(cut:ℕ→ℕ)(p h q:ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>
  let r:=1+n*h
  strips cut p h q n+(2*r+h-1)*(cut (q*p+r)-cut (q*p+r+h))

def blocks(cut:ℕ→ℕ)(p h u:ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>blocks cut p h u n+strips cut p h n u

theorem strips_bound(hs:∀e∈S, ∀z≤e,z∈S)
  (hc:∀a,cut a=(S.filter (fun e=>a≤e i)).card)
  (p h q n:ℕ)(hn:1+n*h≤p):
  2*tailSum S i p (q*p+1) ≤
   strips cut p h q n+2*tailSum S i p (q*p+(1+n*h)):=by
 induction n with
 | zero=>simp[strips]
 | succ n ih=>
  rw[Nat.succ_mul] at hn
  have he:=one_strip hs hc p q (1+n*h) h (by omega)
  have hi:=ih (by omega)
  rw[strips,Nat.succ_mul n h,←Nat.add_assoc 1,←Nat.add_assoc (q*p) (1+n*h) h]
  exact hi.trans (by rw[add_assoc];exact Nat.add_le_add_left he _)

theorem blocks_bound(hs:∀e∈S, ∀z≤e,z∈S)
  (hc:∀a,cut a=(S.filter (fun e=>a≤e i)).card)
  (p h u n:ℕ)(hu:1+u*h=p):
  2*tailSum S i p 0≤blocks cut p h u n+2*tailSum S i p (n*p):=by
 induction n with
 | zero=>simp[blocks]
 | succ n ih=>
  have he:=strips_bound hs hc p h n u hu.le
  have h0:=one_strip hs hc p n 0 1 (by omega)
  simp only[add_zero,Nat.sub_self,mul_zero,zero_mul,zero_add] at h0
  rw[hu] at he
  rw[blocks,Nat.succ_mul n p,add_assoc]
  exact ih.trans (Nat.add_le_add_left (h0.trans he) _)


open Census
def pieces(a w:ℕ)(i:Fin 4)(n:ℕ):=
 (amt (Tests.debitI a w n (i.val*n))).toNat/864

theorem pieces_eq(a w:ℕ)(i:Fin 4)(n:ℕ):
  pieces a w i n=((gridBox a w).filter (fun e=>n≤e i)).card:=by
 rw[pieces,Tests.debitI_eq]
 have hnat (j:ℕ):(864*(j:ℤ)).toNat/864=j:=by omega
 rw[hnat]
 unfold Layers.debit
 have hadd (z:Ex):
   z+Finsupp.single i n∈gridBox a w↔
   z.degree+n≤a∧Finsupp.weight Fin.val z+i.val*n≤w:=by
  rw[gridBox_mem,map_add,map_add,Finsupp.degree_single,Finsupp.weight_single,smul_eq_mul,mul_comm n]
 split
 · rename_i h
   have hc:flat.count (a-n) (w-i.val*n)=(gridBox (a-n) (w-i.val*n)).card:=by
    rw[gridBox,Set.toFinset_card]
    rfl
   rw[hc]
   refine card_bij (fun z _=>z+Finsupp.single i n) ?_ ?_ ?_
   · intro z hz
     obtain⟨hz₁,hz₂⟩:=gridBox_mem.mp hz
     exact mem_filter.mpr ⟨(hadd z).mpr (by omega),by simp⟩
   · intro z _ z' _ h
     exact add_right_cancel h
   intro e he
   obtain⟨he,hv⟩:=mem_filter.mp he
   obtain⟨z,hz⟩:=exists_add_of_le (Finsupp.single_le_iff.mpr hv:Finsupp.single i n≤e)
   rw[add_comm] at hz
   rw[hz,hadd] at he
   exact⟨z,gridBox_mem.mpr (by omega),hz.symm⟩
 rename_i h
 symm
 rw[card_eq_zero,eq_empty_iff_forall_notMem]
 intro e he
 obtain⟨he,hv⟩:=mem_filter.mp he
 obtain⟨z,hz⟩:=exists_add_of_le (Finsupp.single_le_iff.mpr hv:Finsupp.single i n≤e)
 rw[add_comm] at hz
 rw[hz,hadd] at he
 omega


def ledger(i:Fin 4)(n:ℕ):=
 blocks (pieces (144504*2201520) (63006*2201520) i) 2130706433 266338304 8 n

theorem ledger_bound(i:Fin 4)(n:ℕ)
  (h:63006*2201520< i.val*(n*2130706433)):
  2*(∑e∈gridBox (144504*2201520) (63006*2201520),e i%2130706433)≤ledger i n:=by
 have hs:∀e∈gridBox (144504*2201520) (63006*2201520), ∀z≤e,
   z∈gridBox (144504*2201520) (63006*2201520):=by
  intro e he z hz
  obtain⟨d,rfl⟩:=exists_add_of_le hz
  rw[gridBox_mem,map_add,map_add] at he
  exact gridBox_mem.mpr (by omega)
 have hb:=blocks_bound hs (pieces_eq _ _ i) 2130706433 266338304 8 n Dp
 have hz:((gridBox (144504*2201520) (63006*2201520)).filter
   (fun e=>n*2130706433≤e i))= ∅ := by
  apply card_eq_zero.mp
  rw[←pieces_eq,pieces,Tests.debitI_eq,Layers.debit,if_neg (by omega)]
  simp
 simpa only[ledger,tailSum,hz,sum_empty,mul_zero,add_zero,Nat.zero_le,filter_true] using hb


set_option maxHeartbeats 50000000 in
theorem ledger_two:
  ledger 2 33≤39595574723272555128360876135163662303371896558495476:=by decide+kernel

set_option maxHeartbeats 50000000 in
theorem ledger_three:
  ledger 3 22≤39316927303235133174421936931781554874522361593964108:=by decide+kernel

end Aster71.Layers.Frob.Bands
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers.Frob.Bands
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
private theorem joinCost{x y z:ℕ}
  (h₂:2*x≤39595574723272555128360876135163662303371896558495476)
  (h₃:2*y≤39316927303235133174421936931781554874522361593964108)
  (hb:z≤10000*(144504*2201520+1)*(2130706433/10+1)*(2130706433/20+1)*(2130706433/30+1)):
  46180*(x+y+z*2130706433)<35251999523953530187297928*2201520^5:=by omega

private theorem sum_eq(S:Finset Ex)(p:ℕ):
  (∑e∈S,residuePrice p e) =
  (∑e∈S,e 2%p)+(∑e∈S,e 3%p)+
   (S.filter (fun e=>10*(e 1%p+2*(e 2%p)+3*(e 3%p))<p)).card*p:=by
 simp only[residuePrice,sum_add_distrib]
 rw[←sum_filter,sum_const,smul_eq_mul]

theorem residue_estimate:
  46180*(∑e∈gridBox (144504*2201520) (63006*2201520),residuePrice 2130706433 e)
   < 35251999523953530187297928*2201520^5:=by
 rw[sum_eq]
 exact joinCost ((ledger_bound 2 33 Dp).trans ledger_two)
  ((ledger_bound 3 22 Dp).trans ledger_three) bad_card

end Aster71.Layers.Frob.Bands
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.no_thin(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hl:95≤Raw.index H)(hu:Raw.index H≤102):False:=by
 obtain⟨B,l,σ,P,hg,ht⟩:=a.thin_stop g fit hl hu
 have hs:Speeds B l 296 123:=hg.speed
 have hsub:incident P (hits f jets H) jets⊆f.labels:=incident_sub.trans a.incidence.inside
 rcases ht.charge with ⟨h,he⟩|⟨h,_,⟨Q,hQ,hq,htan⟩,he⟩
 · have h₀:Trace B P (incident P (hits f jets H) jets) jets l 296 123 190000:=by
    refine⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun h'=>h.excess ?_⟩
    exact cap_mono h' (fun _=>le_rfl)
     (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (coeff_nonneg h.dim_eq.le))
   exact Frob.Curve.curve_exit g.supply hsub h₀ hs Dp Dp he
 exact Frob.speed_exit g.supply hsub h Dp hs Dp Dp
  he hq htan Frob.Bands.residue_estimate


theorem Leading.limit94(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125):Raw.index H≤94:=by
 by_contra! hx
 have h:=a.off_reach g fit (by omega)
 apply a.no_thin g fit (by omega)
 by_contra! high
 have hm:reachTop (Raw.index H)=292:=by
  unfold reachTop
  rw[List.getElem?_eq_none (by simp;omega)]
  rfl
 have:=a.degree
 omega


end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def ridgeSlopes:ℕ→ List SlopeBand
 | 2=>[⟨83,0,82412904081,82412904081⟩,
   ⟨111,56,81911829899,1084060193536⟩,
   ⟨130,42,81571815275,833183088003⟩,
   ⟨146,35,81285487171,707628214444⟩,
   ⟨158,32,81070741094,653726948887⟩,
   ⟨170,29,80855995016,599825683328⟩,
   ⟨181,27,80659144444,563837819769⟩,
   ⟨193,25,80444398366,527832060704⟩,
   ⟨203,24,80265443301,509757599146⟩,
   ⟨212,23,80104383743,491701033094⟩,
   ⟨221,22,79943324184,473644467042⟩,
   ⟨232,21,79746473613,455552109977⟩,
   ⟨243,20,79549623042,437459752913⟩,
   ⟨256,19,79316981457,419331604834⟩,
   ⟨271,18,79048548860,401167665744⟩,
   ⟨288,17,78744325249,382967935639⟩,
   ⟨307,16,78404310626,364732414523⟩,
   ⟨330,15,77992713977,346425311380⟩,
   ⟨356,14,77527430808,328064521718⟩,
   ⟨387,13,76972670107,309614254523⟩,
   ⟨444,11,75952626236,272803197665⟩,
   ⟨505,10,74861000340,253816065276⟩,
   ⟨572,9,73662001405,234721559847⟩,
   ⟨696,7,71442958600,196711504055⟩,
   ⟨828,6,69080751743,176453790705⟩,
   ⟨977,5,66414321275,155891853743⟩,
   ⟨1156,4,63211025613,134793051588⟩,
   ⟨1383,3,59148745639,112835265120⟩,
   ⟨1471,3,57573941068,111260460549⟩,
   ⟨1501,3,57037075873,110723595354⟩,
   ⟨1736,2,52831631847,88622644835⟩,
   ⟨1782,2,52008438548,87799451536⟩]
 | 3=>[⟨81,0,85330192149,85330192149⟩,
   ⟨109,58,84822346694,1136787931110⟩,
   ⟨128,43,84477737279,864383256760⟩,
   ⟨142,37,84223814551,755305308058⟩,
   ⟨155,33,83988029162,682520172020⟩,
   ⟨167,30,83770381110,627890510981⟩,
   ⟨178,28,83570870396,591416324942⟩,
   ⟨190,26,83353222344,554924001565⟩,
   ⟨200,25,83171848967,536605290526⟩,
   ⟨214,23,82917926240,500076692474⟩,
   ⟨226,22,82700278188,481721706760⟩,
   ⟨238,21,82482630136,463366721046⟩,
   ⟨251,20,82246844746,444993597993⟩,
   ⟨273,18,81847823318,408319901241⟩,
   ⟨295,17,81448801889,389783542149⟩,
   ⟨318,16,81031643123,371229045721⟩,
   ⟨357,14,80324286954,334247014227⟩,
   ⟨397,13,79598793448,315384183059⟩,
   ⟨462,11,78419866500,277930580786⟩,
   ⟨529,10,77204664876,258578041500⟩,
   ⟨641,8,75173283058,220271984357⟩,
   ⟨757,7,73069351889,200030715526⟩,
   ⟨885,6,70747772668,179571798643⟩,
   ⟨1033,5,68063446694,158750135006⟩,
   ⟨1214,4,64780588577,137329939227⟩,
   ⟨1446,3,60572726240,114984739228⟩,
   ⟨1534,3,58976640525,113388653513⟩,
   ⟨1793,2,54279070071,90553745396⟩,
   ⟨1798,2,54188383383,90463058708⟩]
 | 4=>[⟨79,0,88295576222,88295576222⟩,
   ⟨106,61,87799338663,1208928637365⟩,
   ⟨124,45,87468513624,914531111027⟩,
   ⟨138,39,87211205261,803998789677⟩,
   ⟨150,35,86990655235,730261564326⟩,
   ⟨161,32,86788484378,674921886976⟩,
   ⟨171,30,86604692689,637979757625⟩,
   ⟨182,28,86402521832,601019249105⟩,
   ⟨194,26,86181971806,564040361417⟩,
   ⟨204,25,85998180118,545477400898⟩,
   ⟨219,23,85722492585,508443375702⟩,
   ⟨232,22,85483563391,489825277677⟩,
   ⟨252,20,85115980014,452699356638⟩,
   ⟨271,19,84766775806,433970983599⟩,
   ⟨300,17,84233779910,396679650040⟩,
   ⟨328,16,83719163183,377785864482⟩,
   ⟨372,14,82910479754,340218843391⟩,
   ⟨435,12,81752592118,302302618093⟩,
   ⟨498,11,80594704482,282765561625⟩,
   ⟨598,9,78756787598,244169307079⟩,
   ⟨751,7,75944774767,204598956586⟩,
   ⟨906,6,73096003598,183371016586⟩,
   ⟨1072,5,70045061572,161940905728⟩,
   ⟨1265,4,66497881988,140014557313⟩,
   ⟨1506,3,62068502300,117206008794⟩,
   ⟨1595,3,60432756274,115570262768⟩,
   ⟨1814,2,56407718300,93166055963⟩]
 | 5=>[⟨76,0,91327677300,91327677300⟩,
   ⟨102,65,90843531300,1301208531300⟩,
   ⟨120,48,90508353300,984316353300⟩,
   ⟨134,41,90247659300,853708659300⟩,
   ⟨145,37,90042828300,779019828300⟩,
   ⟨156,34,89837997300,722951997300⟩,
   ⟨167,31,89633166300,666884166300⟩,
   ⟨178,29,89428335300,629437335300⟩,
   ⟨190,27,89204883300,591971883300⟩,
   ⟨200,26,89018673300,573164673300⟩,
   ⟨214,24,88757979300,535661979300⟩,
   ⟨227,23,88515906300,516798906300⟩,
   ⟨246,21,88162107300,479203107300⟩,
   ⟨264,20,87826929300,460246929300⟩,
   ⟨291,18,87324162300,422502162300⟩,
   ⟨329,16,86616564300,384552564300⟩,
   ⟨380,14,85666893300,346360893300⟩,
   ⟨450,12,84363423300,307815423300⟩,
   ⟨548,10,82538565300,268748565300⟩,
   ⟨687,8,79950246300,228918246300⟩,
   ⟨891,6,76151562300,187877562300⟩,
   ⟨1093,5,72390120300,165495120300⟩,
   ⟨1308,4,68386605300,142870605300⟩,
   ⟨1563,3,63638250300,119501250300⟩,
   ⟨1831,2,58209246000,95451246000⟩]
 | 6=>[⟨74,0,94389495213,94389495213⟩,
   ⟨98,68,93936787265,1376609306746⟩,
   ⟨115,51,93616119135,1055620508746⟩,
   ⟨128,44,93370902330,923335473759⟩,
   ⟨139,39,93163411187,828813826772⟩,
   ⟨149,36,92974782875,772036704953⟩,
   ⟨158,34,92805017395,734141277136⟩,
   ⟨167,32,92635251914,696245849317⟩,
   ⟨177,30,92446623603,658331558668⟩,
   ⟨188,28,92239132460,620398405188⟩,
   ⟨201,26,91993915655,582427526045⟩,
   ⟨213,25,91767561681,563338340902⟩,
   ⟨229,23,91465756382,525310873266⟩,
   ⟨245,22,91163951083,506146236798⟩,
   ⟨268,20,90730105966,467986729343⟩,
   ⟨299,18,90145358200,429676319239⟩,
   ⟨340,16,89371982122,391177280824⟩,
   ⟨396,14,88315663577,352395299941⟩,
   ⟨472,12,86882088408,313236062434⟩,
   ⟨576,10,84920353966,273548665655⟩,
   ⟨723,8,82147517784,233050167135⟩,
   ⟨937,6,78110871914,191287858927⟩,
   ⟨1145,5,74187403031,168501558876⟩,
   ⟨1366,4,70018717343,145470042019⟩,
   ⟨1626,3,65114381239,121702874746⟩,
   ⟨1847,2,60945695551,98671357889⟩]
 | 7=>[⟨71,0,97518513794,97518513794⟩,
   ⟨94,72,97079106560,1472614794872⟩,
   ⟨110,54,96773431962,1128425198196⟩,
   ⟨122,46,96544176014,975358643547⟩,
   ⟨132,42,96353129391,898748947573⟩,
   ⟨141,39,96181187430,841263018599⟩,
   ⟨150,36,96009245469,783777089625⟩,
   ⟨158,34,95856408170,745414927651⟩,
   ⟨167,32,95684466209,707033661015⟩,
   ⟨177,30,95493419586,668633289716⟩,
   ⟨186,29,95321477625,649356685418⟩,
   ⟨198,27,95092221677,610918104794⟩,
   ⟨209,26,94882070391,591603291171⟩,
   ⟨224,24,94595500456,553107396560⟩,
   ⟨239,23,94308930521,533716164288⟩,
   ⟨261,21,93888627949,495086537040⟩,
   ⟨290,19,93334592742,456323177158⟩,
   ⟨329,17,92589510910,417368770651⟩,
   ⟨381,15,91596068469,378166003534⟩,
   ⟨450,13,90277846768,338638457158⟩,
   ⟨545,11,88462903845,298614189560⟩,
   ⟨676,9,85960193079,257902154118⟩,
   ⟨861,7,82425830547,216158466911⟩,
   ⟨1133,5,77229362391,172752674080⟩,
   ⟨1395,4,72223940858,148642590209⟩,
   ⟨1679,3,66798216755,124112203768⟩,
   ⟨1863,2,63282958884,101492283560⟩]
 | 8=>[⟨67,0,100715458535,100715458535⟩,
   ⟨89,78,100289835677,1609316329184⟩,
   ⟨103,59,100018984768,1241462101652⟩,
   ⟨114,51,99806173340,1086477342172⟩,
   ⟨123,46,99632054898,989570756197⟩,
   ⟨131,42,99477282950,912030010223⟩,
   ⟨138,40,99341857496,873201597756⟩,
   ⟨145,38,99206432041,834373185288⟩,
   ⟨152,36,99071006587,795544772821⟩,
   ⟨159,34,98935581132,756716360353⟩,
   ⟨165,33,98819502171,737253787886⟩,
   ⟨174,31,98645383729,698386682431⟩,
   ⟨182,30,98490611781,678885416976⟩,
   ⟨193,28,98277800353,639979618535⟩,
   ⟨203,27,98084335418,620439660094⟩,
   ⟨218,25,97794138015,581456475678⟩,
   ⟨232,24,97523287106,561839131262⟩,
   ⟨253,22,97117010742,522739867885⟩,
   ⟨281,20,96575308924,483505179054⟩,
   ⟨318,18,95859488664,444096371781⟩,
   ⟨366,16,94930856976,404474753080⟩,
   ⟨430,14,93692681392,364543590483⟩,
   ⟨543,11,91506527625,304317956197⟩,
   ⟨691,9,88643246587,262761688146⟩,
   ⟨892,7,84754601392,220180055938⟩,
   ⟨1179,5,79202157755,175934625288⟩,
   ⟨1451,4,73939911522,151325885548⟩,
   ⟨1743,3,68290735418,126330215938⟩,
   ⟨1879,2,65659612301,104352599314⟩]
 | 9=>[⟨64,0,103941878280,103941878280⟩,
   ⟨84,83,103550111787,1729381059839⟩,
   ⟨97,63,103295463566,1337359918112⟩,
   ⟨107,55,103099580319,1180457437462⟩,
   ⟨114,50,102962462047,1082378695814⟩,
   ⟨120,47,102844932098,1023496191839⟩,
   ⟨126,44,102727402150,964613687865⟩,
   ⟨132,42,102609872202,925319508566⟩,
   ⟨138,40,102492342254,886025329267⟩,
   ⟨144,38,102374812306,846731149969⟩,
   ⟨149,37,102276870683,827044883671⟩,
   ⟨155,35,102153113181,787744476818⟩,
   ⟨161,34,102041810787,768044849749⟩,
   ⟨167,33,101924280839,748338995125⟩,
   ⟨173,32,101806750891,728633140502⟩,
   ⟨182,30,101630455969,689280196229⟩,
   ⟨190,29,101473749371,669535164956⟩,
   ⟨199,28,101297454449,649770545359⟩,
   ⟨213,26,101023217904,610319659463⟩,
   ⟨226,25,100768569683,590476686567⟩,
   ⟨245,23,100396391514,550927859047⟩,
   ⟨271,21,99887095072,511241913254⟩,
   ⟨306,19,99201503709,471379672541⟩,
   ⟨351,17,98320029098,431321548579⟩,
   ⟨411,15,97144729618,390969599748⟩,
   ⟨514,12,95127132176,330187028280⟩,
   ⟨647,10,92521884995,288405131749⟩,
   ⟨884,7,87879452047,224997724775⟩,
   ⟨1203,5,81630776475,179572399852⟩,
   ⟨1498,4,75852220696,154205519398⟩,
   ⟨1806,3,69819016696,128583990722⟩,
   ⟨1896,2,68056067475,107232716826⟩]
 | 10=>[⟨68,0,106780327882,106780327882⟩,
   ⟨91,79,106324234298,1672906545987⟩,
   ⟨107,59,106006951804,1275986146610⟩,
   ⟨120,50,105749159778,1097256951986⟩,
   ⟨131,45,105531028064,997888041052⟩,
   ⟨141,41,105332726505,918369116116⟩,
   ⟨152,38,105114594791,858660516869⟩,
   ⟨163,35,104896463077,798951917623⟩,
   ⟨174,33,104678331363,759073474221⟩,
   ⟨186,31,104440369492,719175200661⟩,
   ⟨200,29,104162747311,679237266792⟩,
   ⟨217,27,103825634661,639239842454⟩,
   ⟨237,25,103429031544,599182927648⟩,
   ⟨268,22,102814296713,539077725285⟩,
   ⟨305,20,102080580947,498683697831⟩,
   ⟨362,17,100950262064,438062911415⟩,
   ⟨449,14,99225038505,376847220324⟩,
   ⟨585,11,96528137311,314659851597⟩,
   ⟨804,8,92185333181,250826579935⟩,
   ⟨1086,6,86593229233,205574164298⟩,
   ⟨1477,4,78839638298,158160261675⟩,
   ⟨1844,3,71561971103,131052438636⟩,
   ⟨1909,2,70273010973,109933322662⟩]
 | 11=>[⟨64,0,110118655171,110118655171⟩,
   ⟨85,86,109697143443,1835888026560⟩,
   ⟨99,65,109416135625,1414095291470⟩,
   ⟨110,55,109195343768,1213154629483⟩,
   ⟨119,50,109014695885,1112614046535⟩,
   ⟨128,46,108834048002,1032145450600⟩,
   ⟨136,43,108673472106,971768913665⟩,
   ⟨144,40,108512896210,911392376730⟩,
   ⟨152,38,108352320314,871087826808⟩,
   ⟨161,36,108171672430,830763204898⟩,
   ⟨170,34,107991024547,790438582989⟩,
   ⟨181,32,107770232690,750073817106⟩,
   ⟨194,30,107509296859,709668907249⟩,
   ⟨210,28,107188145067,669203781431⟩,
   ⟨229,26,106806777314,628678439652⟩,
   ⟨252,24,106345121612,588072809924⟩,
   ⟨289,21,105602458093,527114185366⟩,
   ⟨333,19,104719290664,486087043911⟩,
   ⟨402,16,103334323560,424486115768⟩,
   ⟨509,13,101186620950,362122452119⟩,
   ⟨676,10,97834599119,298554469249⟩,
   ⟨949,7,92354946664,232858855755⟩,
   ⟨1301,5,85289607236,185649542301⟩,
   ⟨1811,3,75052893859,135268854898⟩,
   ⟨1926,3,72744615352,132960576391⟩]
 | 12=>[⟨60,0,113506045789,113506045789⟩,
   ⟨79,93,113120083243,2002305174153⟩,
   ⟨91,71,112876317425,1555157408335⟩,
   ⟨100,61,112693493061,1351836402152⟩,
   ⟨107,56,112551296334,1250125114516⟩,
   ⟨114,52,112409099607,1168727645062⟩,
   ⟨120,49,112287216698,1107664307608⟩,
   ⟨125,47,112185647607,1066935102153⟩,
   ⟨130,45,112084078516,1026205896698⟩,
   ⟨135,43,111982509425,985476691244⟩,
   ⟨141,41,111860626516,944727171971⟩,
   ⟨146,40,111759057425,924311784698⟩,
   ⟨152,38,111637174516,883562265426⟩,
   ⟨158,37,111515291607,863126564335⟩,
   ⟨166,35,111352781061,822336417425⟩,
   ⟨176,33,111149642880,781505642880⟩,
   ⟨185,32,110966818516,761009000335⟩,
   ⟨197,30,110723052698,720137598153⟩,
   ⟨213,28,110398031607,679184940698⟩,
   ⟨232,26,110012069061,638171341789⟩,
   ⟨257,24,109504223607,597035859971⟩,
   ⟨296,21,108711984698,535302166517⟩,
   ⟨354,18,107533783243,473182510516⟩,
   ⟨441,15,105766481061,410473753789⟩,
   ⟨574,12,103064743243,346830561425⟩,
   ⟨782,9,98839469061,281663832698⟩,
   ⟨1124,6,91892143243,213775052334⟩,
   ⟨1572,4,82791552698,164046825426⟩,
   ⟨1942,3,75275439970,136216894516⟩]
 | 13=>[⟨63,0,116489978590,116489978590⟩,
   ⟨85,90,116037754305,1966046195864⟩,
   ⟨99,67,115749975214,1492978481708⟩,
   ⟨111,57,115503307422,1287175320410⟩,
   ⟨122,51,115277195279,1163615312163⟩,
   ⟨133,46,115051083136,1060610953266⟩,
   ⟨144,42,114823857272,978161130000⟩,
   ⟨155,39,114598858850,916269183526⟩,
   ⟨168,36,114331635409,854335012033⟩,
   ⟨181,34,114064411967,812956489890⟩,
   ⟨198,31,113714965928,750940095799⟩,
   ⟨221,28,113242185993,688800367812⟩,
   ⟨251,25,112625516512,626516750279⟩,
   ⟨293,22,111762179240,563986464955⟩,
   ⟨351,19,110569951577,501127289240⟩,
   ⟨435,16,108843277032,437733666643⟩,
   ⟨585,12,105759929629,352427721837⟩,
   ⟨811,9,101114352876,286115197032⟩,
   ⟨1173,6,93673207811,217007103915⟩,
   ⟨1642,4,84032608266,166255205669⟩,
   ⟨1956,3,77578134370,139245082422⟩]
 | 14=>[⟨232,0,108877906519,108877906519⟩,
   ⟨419,22,104988777662,562533349091⟩,
   ⟨678,12,99602230207,349171996441⟩,
   ⟨1056,7,91740782571,237323146208⟩,
   ⟨1566,4,81134067506,164323989584⟩,
   ⟨1912,3,73938139246,136330580805⟩]
 | 15=>[⟨223,0,109377346404,109377346404⟩,
   ⟨389,25,105924964637,625861977625⟩,
   ⟨610,14,101328721443,392493448716⟩,
   ⟨957,8,94111995702,260491839858⟩,
   ⟨1411,5,84669939547,188657342145⟩,
   ⟨1972,3,73002552975,135394994534⟩]
 | 16=>[⟨59,0,119970172089,119970172089⟩,
   ⟨78,98,119575019959,2157728110869⟩,
   ⟨91,74,119304652712,1658318211154⟩,
   ⟨101,63,119096677907,1429337950635⟩,
   ⟨109,57,118930298063,1304386687674⟩,
   ⟨116,53,118784715699,1221051183232⟩,
   ⟨123,50,118639133336,1158513159311⟩,
   ⟨130,47,118493550972,1095975135388⟩,
   ⟨138,44,118327171128,1033416313986⟩,
   ⟨145,42,118181588764,991675770583⟩,
   ⟨153,40,118015208920,949914429700⟩,
   ⟨161,38,117848829076,908153088817⟩,
   ⟨171,36,117640854271,866350152973⟩,
   ⟨185,33,117349689543,803666546686⟩,
   ⟨201,31,117016929855,761738825959⟩,
   ⟨224,28,116538587803,698868042349⟩,
   ⟨255,25,115893865907,635830878895⟩,
   ⟨299,22,114978776764,572523348193⟩,
   ⟨361,19,113689332972,508841462843⟩,
   ⟨468,15,111464002556,423426210349⟩,
   ⟨623,12,108240393076,357810159310⟩,
   ⟨913,8,102209123725,268588967881⟩,
   ⟨1380,5,92496700323,196484102921⟩,
   ⟨1972,3,80184591855,142577033414⟩]
 | 17=>[⟨196,0,114530909089,114530909089⟩,
   ⟨341,28,111480208894,700580936167⟩,
   ⟨551,15,107061953439,422651628764⟩,
   ⟨871,9,100329373699,289683178894⟩,
   ⟨1370,5,89830757167,195027315609⟩,
   ⟨1940,3,77838349504,140956284569⟩]
 | 18=>[⟨188,0,115015117102,115015117102⟩,
   ⟨322,30,112195849336,743375199986⟩,
   ⟨504,17,108366694609,466034993311⟩,
   ⟨763,11,102917512881,334349941453⟩,
   ⟨1138,7,95027770998,242302952817⟩,
   ⟨1696,4,83287835076,167445081830⟩,
   ⟨1988,3,77144356063,140262291128⟩]
 | 19=>[⟨55,0,123499428917,123499428917⟩,
   ⟨72,107,123141760618,2374348111268⟩,
   ⟨82,82,122931367501,1848154925943⟩,
   ⟨90,72,122763053008,1637593494567⟩,
   ⟨96,65,122636817137,1490192076878⟩,
   ⟨101,61,122531620579,1405929633567⟩,
   ⟨106,58,122426424021,1342706501944⟩,
   ⟨111,55,122321227462,1279483370320⟩,
   ⟨115,53,122237070215,1237320589696⟩,
   ⟨119,51,122152912969,1195157809073⟩,
   ⟨123,49,122068755722,1152995028450⟩,
   ⟨126,48,122005637787,1131892598826⟩,
   ⟨131,46,121900441228,1089708778891⟩,
   ⟨135,45,121816283982,1068585309957⟩,
   ⟨140,43,121711087423,1026401490021⟩,
   ⟨145,42,121605890865,1005256981775⟩,
   ⟨151,40,121479654995,963052122528⟩,
   ⟨157,39,121353419124,941886574969⟩,
   ⟨165,37,121185104631,899639637099⟩,
   ⟨175,35,120974711514,857350620605⟩,
   ⟨188,33,120701200462,814998486177⟩,
   ⟨203,31,120385610787,772604273125⟩,
   ⟨221,29,120006903176,730146942138⟩,
   ⟨249,26,119417802449,666439906346⟩,
   ⟨290,23,118555190670,602459359502⟩,
   ⟨348,20,117334910592,538121144359⟩,
   ⟨448,16,115230979423,451859966436⟩,
   ⟨620,12,111612217813,364083958073⟩,
   ⟨875,9,106247193332,295600998527⟩,
   ⟨1275,6,97831468657,224067338787⟩,
   ⟨1786,4,87080380384,171237627138⟩,
   ⟨1988,3,82830439423,145948374488⟩]
 | 20=>[⟨112,0,123223403520,123223403520⟩,
   ⟨173,52,121925253805,1228544682377⟩,
   ⟨241,33,120478136091,822755850377⟩,
   ⟨328,24,118626676662,629374105234⟩,
   ⟨464,17,115732441234,477511869806⟩,
   ⟨675,12,111242120091,366615834377⟩,
   ⟨1006,8,104198061805,274447204663⟩,
   ⟨1483,5,94046956662,200452670948⟩,
   ⟨1984,3,83385104091,147228532663⟩]
 | 21=>[⟨105,0,123691896000,123691896000⟩,
   ⟨159,56,122542714285,1314286714285⟩,
   ⟨215,37,121350970285,908753256000⟩,
   ⟨288,27,119797446857,694388304000⟩,
   ⟨393,20,117562926857,543185784000⟩,
   ⟨569,14,113817445714,411753445714⟩,
   ⟨833,10,108199224000,321010652572⟩,
   ⟨1293,6,98409898285,226096755428⟩,
   ⟨1851,4,86535020571,171659592000⟩,
   ⟨2002,3,83321568000,147164996572⟩]
 | 22=>[⟨59,0,126587975451,126587975451⟩,
   ⟨78,101,126183633737,2275579062309⟩,
   ⟨92,76,125885697737,1743252554880⟩,
   ⟨102,65,125672886308,1508947172023⟩,
   ⟨112,58,125460074880,1359766360595⟩,
   ⟨121,53,125268544594,1253169116023⟩,
   ⟨130,49,125077014308,1167853014308⟩,
   ⟨139,46,124885484022,1103818055451⟩,
   ⟨149,43,124672672594,1039761815452⟩,
   ⟨160,40,124438580022,975684294308⟩,
   ⟨174,37,124140644022,911542929737⟩,
   ⟨191,34,123778864594,847337721737⟩,
   ⟨213,31,123310679451,783026108023⟩,
   ⟨242,28,122693526308,718565526308⟩,
   ⟨287,24,121735874880,632483303452⟩,
   ⟨357,20,120246194880,545869052023⟩,
   ⟨470,16,117841425737,458339711452⟩,
   ⟨657,12,113861852022,369235566308⟩,
   ⟨990,8,106775231451,277024374309⟩,
   ⟨1512,5,95666474880,202072189166⟩,
   ⟨2002,3,85238714880,149082143452⟩]
 | 23=>[⟨69,0,129262160812,129262160812⟩,
   ⟨95,87,128702563487,2001201303747⟩,
   ⟨116,63,128250581032,1484197944669⟩,
   ⟨135,52,127841644526,1247036293877⟩,
   ⟨156,44,127389662071,1074400519214⟩,
   ⟨181,38,126851587721,944724600709⟩,
   ⟨211,33,126205898500,836464041358⟩,
   ⟨253,28,125301933591,727945206319⟩,
   ⟨316,23,123945986227,618974388825⟩,
   ⟨419,18,121729119903,509142652371⟩,
   ⟨575,14,118371535955,419693172319⟩,
   ⟨830,10,112883177578,328112917838⟩,
   ⟨1286,6,103068701422,232206545578⟩,
   ⟨1819,4,91596956266,177688852370⟩,
   ⟨2013,3,87421499305,151990421383⟩]
 | 24=>[⟨62,0,129735977070,129735977070⟩,
   ⟨84,98,129262471641,2238513926187⟩,
   ⟨100,72,128918104057,1678572233928⟩,
   ⟨115,60,128595259447,1419973701006⟩,
   ⟨129,52,128293937810,1247488587161⟩,
   ⟨143,47,127992616174,1139572395395⟩,
   ⟨159,42,127648248589,1031613157680⟩,
   ⟨178,38,127239312083,945112325071⟩,
   ⟨201,34,126744283680,858525400564⟩,
   ⟨232,30,126077071485,771766292265⟩,
   ⟨276,26,125130060628,684727385304⟩,
   ⟨350,21,123537360550,575519815096⟩,
   ⟨461,17,121148310434,487038868876⟩,
   ⟨669,12,116671531836,374947220148⟩,
   ⟨1026,8,108987830109,281171622317⟩,
   ⟨1577,5,97128671421,204743541551⟩,
   ⟨2018,3,87637039875,152205961953⟩]
 | 25=>[⟨54,0,130231316302,130231316302⟩,
   ⟨72,112,129843902770,2540416993680⟩,
   ⟨83,84,129607150055,1937536968237⟩,
   ⟨92,73,129413443289,1700590547186⟩,
   ⟨99,66,129262782471,1549779068186⟩,
   ⟨106,61,129112121653,1442013537238⟩,
   ⟨112,57,128982983809,1355792503290⟩,
   ⟨118,54,128853845964,1291094443367⟩,
   ⟨124,51,128724708120,1226396383445⟩,
   ⟨130,49,128595570276,1183221297549⟩,
   ⟨138,46,128423386484,1118480191679⟩,
   ⟨145,44,128272725666,1075283582809⟩,
   ⟨153,42,128100541874,1032065450965⟩,
   ⟨164,39,127863789159,967259776172⟩,
   ⟨176,37,127605513471,923955552433⟩,
   ⟨193,34,127239622912,859020739796⟩,
   ⟨215,31,126766117484,793978312290⟩,
   ⟨245,28,126120428263,728763700991⟩,
   ⟨293,24,125087325510,641638702134⟩,
   ⟨368,20,123473102458,553932582978⟩,
   ⟨488,16,120890345575,465257929991⟩,
   ⟨687,12,116607273744,374882962056⟩,
   ⟨1038,8,109052709861,281236502069⟩,
   ⟨1584,5,97301166042,204916036172⟩,
   ⟨2018,3,87960195315,152529117393⟩]
 | 26=>[⟨56,0,133445064109,133445064109⟩,
   ⟨74,110,133053297615,2527181869044⟩,
   ⟨87,83,132770355148,1939249186317⟩,
   ⟨97,71,132552707096,1677853875928⟩,
   ⟨106,63,132356823849,1503539551122⟩,
   ⟨114,58,132182705407,1394541406706⟩,
   ⟨122,54,132008586966,1307308067486⟩,
   ⟨131,50,131812703719,1220052963460⟩,
   ⟨140,47,131616820472,1154562664628⟩,
   ⟨150,44,131399172420,1089050600992⟩,
   ⟨161,41,131159759563,1023516772551⟩,
   ⟨175,38,130855052290,957917649693⟩,
   ⟨193,35,130463285797,892231467616⟩,
   ⟨220,31,129875636057,804584597096⟩,
   ⟨259,27,129026808654,716676548914⟩,
   ⟨317,23,127764449953,628354969434⟩,
   ⟨406,19,125827382290,539358680992⟩,
   ⟨569,14,122279719044,426986991772⟩,
   ⟨838,10,116424986446,334073038395⟩,
   ⟨1317,6,105999644758,236588475927⟩,
   ⟨1873,4,93898413070,180957633850⟩,
   ⟨2032,3,90437809044,155732224629⟩]
 | 27=>[⟨51,0,137182175165,137182175165⟩,
   ⟨67,122,136830068983,2821639705347⟩,
   ⟨77,93,136610002620,2183227184439⟩,
   ⟨84,81,136455956165,1918993501620⟩,
   ⟨90,74,136323916347,1764815007257⟩,
   ⟨95,69,136213883165,1654671792256⟩,
   ⟨99,66,136125856620,1588563856620⟩,
   ⟨103,63,136037830074,1522455920984⟩,
   ⟨107,60,135949803529,1456347985348⟩,
   ⟨111,58,135861776983,1412246686074⟩,
   ⟨115,56,135773750438,1368145386802⟩,
   ⟨119,54,135685723892,1324044087529⟩,
   ⟨124,52,135575690710,1279920781620⟩,
   ⟨129,50,135465657529,1235797475711⟩,
   ⟨134,48,135355624347,1191674169802⟩,
   ⟨140,46,135223584529,1147528857257⟩,
   ⟨147,44,135069538074,1103361538074⟩,
   ⟨156,42,134871478347,1059150205620⟩,
   ⟨166,40,134651411983,1014916866529⟩,
   ⟨180,37,134343319074,948588864529⟩,
   ⟨199,34,133925192983,882150829347⟩,
   ⟨224,31,133375027074,815580754347⟩,
   ⟨263,27,132516768256,726695950075⟩,
   ⟨323,23,131196370074,637349006438⟩,
   ⟨416,19,129149752892,547275843802⟩,
   ⟨587,14,125386618074,433479527165⟩,
   ⟨869,10,119180746620,339247110257⟩,
   ⟨1365,6,108265454983,240305273165⟩,
   ⟨1935,4,95721672256,183748217711⟩,
   ⟨2048,3,93234922347,159254831438⟩]
 | 28=>[⟨54,0,140456797153,140456797153⟩,
   ⟨72,117,140056324737,2743127026036⟩,
   ⟨84,88,139789343127,2097654485985⟩,
   ⟨93,75,139589106919,1808224171855⟩,
   ⟨101,68,139411119179,1652306911387⟩,
   ⟨109,62,139233131438,1518638118451⟩,
   ⟨117,58,139055143698,1429466260582⟩,
   ⟨125,54,138877155958,1340294402712⟩,
   ⟨134,50,138676919750,1251100296374⟩,
   ⟨144,47,138454435075,1184132409101⟩,
   ⟨155,44,138209701932,1117142273361⟩,
   ⟨171,40,137853726451,1027792427750⟩,
   ⟨189,37,137453254036,960646552738⟩,
   ⟨215,33,136874793880,871074222452⟩,
   ⟨253,29,136029352114,781234910556⟩,
   ⟨315,24,134649947127,668613167907⟩,
   ⟨420,19,132313858036,555034741153⟩,
   ⟨605,14,128197891542,439676436997⟩,
   ⟨955,9,120410927906,320647135699⟩,
   ⟨1452,6,109353439542,242844244737⟩,
   ⟨2062,3,95781874348,162527276946⟩]
 | 29=>[⟨48,0,144309926882,144309926882⟩,
   ⟨63,134,143972572401,3157672598376⟩,
   ⟨72,102,143770159713,2437780627246⟩,
   ⟨79,89,143612727622,2145249312038⟩,
   ⟨85,81,143477785830,1965191980636⟩,
   ⟨90,75,143365334336,1830137736934⟩,
   ⟨94,71,143275373142,1740086580935⟩,
   ⟨98,68,143185411947,1672525723636⟩,
   ⟨102,65,143095450752,1604964866337⟩,
   ⟨105,63,143027979856,1559916798038⟩,
   ⟨108,61,142960508960,1514868729740⟩,
   ⟨112,59,142870547765,1469798171142⟩,
   ⟨116,57,142780586570,1424727612545⟩,
   ⟨120,55,142690625375,1379657053947⟩,
   ⟨125,53,142578173882,1334564005051⟩,
   ⟨130,51,142465722388,1289470956155⟩,
   ⟨136,49,142330780596,1244355416960⟩,
   ⟨142,47,142195838804,1199239877766⟩,
   ⟨150,45,142015916414,1154079357973⟩,
   ⟨159,43,141813503726,1108896347882⟩,
   ⟨171,40,141543620142,1041155568194⟩,
   ⟨188,37,141161285064,973302337013⟩,
   ⟨210,34,140666498492,905336654337⟩,
   ⟨244,30,139901828336,814610789375⟩,
   ⟨295,26,138754823103,723502589337⟩,
   ⟨382,21,136798167116,609094439844⟩,
   ⟨534,16,133379641713,493224420934⟩,
   ⟨814,11,127082358077,374475643792⟩,
   ⟨1282,7,116556898284,273988989194⟩,
   ⟨1966,4,101173533973,191134728779⟩,
   ⟨2078,3,98654620518,166125516622⟩]
 | 30=>[⟨84,0,145551786610,145551786610⟩,
   ⟨125,76,144619769286,1872261639416⟩,
   ⟨166,51,143687751961,1303026375338⟩,
   ⟨217,38,142528413338,1006349348403⟩,
   ⟨290,29,140868967857,800100734091⟩,
   ⟨413,21,138072915883,615447643156⟩,
   ⟨617,15,133435561390,474417509442⟩,
   ⟨1016,9,124365441571,328954610403⟩,
   ⟨1676,5,109362235857,223022885208⟩,
   ⟨2082,3,100132991130,168329380741⟩]
 | _=>[]

def ridgeValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (ridgeSlopes j)=true)
instance:Decidable (ridgeValidI A h k c z d f κ n l j):=by unfold ridgeValidI;infer_instance
theorem ridgeValidI.sound(Thinhv:ridgeValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Thinhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def ridgeGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Thinmv b u s b u
 let c:=Thinmv b u s r t
 let y:=Thinmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ThinvRate u≤ s∧5920≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ThinvRate u ∧
  194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  ridgeValidI (occI 144500 63000 b u r t z) (Thinhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (ridgeGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold ridgeGateI;dsimp only;infer_instance

theorem ridgeGateI.sound(hg:ridgeGateI b u r t z n m L₀ s f κ ε p q j):
  ThinGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Thinhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Thinmv_eq hs]
   exact_mod_cast hk
 · rw[←Thinmv_eq hs]
   exact thinMargin hg'.2.2.2.1 hq he
 rw[←Thinhv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Thinhv b u s) (Thinmv b u s b u) (Thinmv b u s r t)
   (↑(Thinmv b u s 144503 63003+ε+z*Thinmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=ridgeValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def ridgeWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Thinmv D.lo u D.left D.lo u) (Thinmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ThinvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  ridgeGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  ridgeGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (ridgeWindowI D u r t z n f):=by
 unfold ridgeWindowI;dsimp only;infer_instance

theorem ridgeWindowI.sound(h:ridgeWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Thinhv:b≤D.hi):
  ThinLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact ThinLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Thinhv



def ridgeTop(u:ℕ):=([125,131,137,143,149,155,160,166,171,202,207,212,217,222,227,232,237,241,246,251,255,260,265,269,274,278,283,287,292,292]:List ℕ)[u-65]?.getD 292

def ridgeCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (ridgeTop u< i)
 | i,D::Ds=>decide (D.lo≤ i∧ridgeWindowI D u r t z n 6160000000) &&
   ridgeCover r t z u n (D.hi+1) Ds

theorem ridgeCover.sound{R:List Window}
  (ht:ridgeCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤ridgeTop u)(hu:3≤u):
  ThinLicensed 144500 63000 b u r t z n 6160000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[ridgeCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[ridgeCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def ridgeGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (94< i)
 | i,R::Rs=>decide (coupledLight ((i+2)/3) i r t z) && ridgeCover r t z i (c*i*1000000000000) ((i+2)/3) R && ridgeGrid r t z c (i+1) Rs

theorem ridgeGrid.sound{R:List (List Window)}(ht:ridgeGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤ridgeTop u)(hu:65≤u)(hu':u≤94)(hl:u≤3*b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  ThinLicensed 144500 63000 b u r t z (c*u*1000000000000) 6160000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[ridgeGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[ridgeGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),ridgeCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt


def ridgeRows:List (List Window):=[
[⟨22,36,5920,5920,148124800363,1,1⟩,⟨37,76,5920,5920,167048794779,1,1⟩,⟨77,125,5920,5920,186185987263,1,1⟩],
[⟨22,43,5920,5920,154059689791,1,1⟩,⟨44,102,5920,5920,182074752692,1,1⟩,⟨103,131,5920,5920,190555099848,1,1⟩],
[⟨23,52,5920,5920,161020759363,1,1⟩,⟨53,134,5920,5920,194066285604,1,1⟩,⟨135,137,5920,5920,194945178131,1,1⟩],
[⟨23,59,5920,5920,167089977121,1,1⟩,⟨60,143,5920,5920,199356255812,1,1⟩],
[⟨23,66,5920,5920,173221800564,1,1⟩,⟨67,149,5920,5920,203788357190,1,1⟩],
[⟨24,76,5920,5920,180890922546,1,1⟩,⟨77,155,5920,5920,208241498132,1,1⟩],
[⟨24,84,5920,5920,187651980401,1,1⟩,⟨85,160,5920,5920,212417241390,1,1⟩],
[⟨24,91,5920,5920,193982162388,1,1⟩,⟨92,166,5920,5920,216911068077,1,1⟩],
[⟨25,103,5920,5920,200526366688,1,1⟩,⟨104,171,5920,5920,221124611774,1,1⟩],
[⟨25,111,5920,5920,205580856488,1,1⟩,⟨112,202,5920,5920,233216090948,1,2⟩],
[⟨25,119,5920,5920,210660486946,1,1⟩,⟨120,207,5920,5920,237504616457,1,3⟩],
[⟨26,131,5920,5920,216997867066,1,1⟩,⟨132,212,5920,5920,241811266172,1,4⟩],
[⟨26,139,5920,5920,222133246738,1,1⟩,⟨140,217,5920,5920,246135996115,1,5⟩],
[⟨26,148,5920,5920,227604819155,1,1⟩,⟨149,222,5920,5920,250478761418,1,6⟩],
[⟨27,161,5920,5920,234351321175,1,1⟩,⟨162,227,5920,5920,254839516440,1,7⟩],
[⟨27,170,5920,5920,239884773587,1,1⟩,⟨171,232,5920,5920,259218214858,1,8⟩],
[⟨27,179,5920,5920,245446888878,1,1⟩,⟨180,237,5920,5920,263614809756,1,9⟩],
[⟨28,193,5920,5920,252614657753,1,1⟩,⟨194,241,5920,5920,267715333606,1,10⟩],
[⟨28,202,5920,5920,258241014067,1,1⟩,⟨203,246,5920,5920,272146068850,1,11⟩],
[⟨28,212,5920,5920,264214297384,1,1⟩,⟨213,251,5920,5920,276594558085,1,12⟩],
[⟨29,226,5920,5920,271496233533,1,1⟩,⟨227,255,5920,5920,280742283369,1,13⟩],
[⟨29,236,5920,5920,277538363193,1,14⟩,⟨237,260,5920,5920,285224629888,15,16⟩],
[⟨29,246,5920,5920,283612335867,1,17⟩,⟨247,265,5920,5920,289724586016,18,19⟩],
[⟨30,262,5920,5920,291657509443,1,20⟩,⟨263,269,5920,5920,293919101501,21,22⟩],
[⟨30,272,5920,5920,297803569089,1,23⟩,⟨273,274,5920,5920,298452630485,24,25⟩],
[⟨30,278,5920,5920,302677606287,1,26⟩],
[⟨31,283,5920,5920,307244520101,1,27⟩],
[⟨31,287,5920,5920,311499779205,1,28⟩],
[⟨31,292,5920,5920,316099890534,1,29⟩],
[⟨32,292,5920,5920,319057024280,1,30⟩]]


set_option maxHeartbeats 68000000 in
theorem ridgeReady:ridgeGrid 0 0 0 2069 65 ridgeRows=true:=by decide+kernel

theorem ridgeTable{u b:ℕ}(hu:65≤u)(hu':u≤94)
  (hb:b≤ridgeTop u)(hx:u≤3*b):ThinPrice b u:=
 ridgeGrid.sound ridgeReady hu hb hu hu' hx

theorem ridgeLast{u:ℕ}(hu:93≤u)(hu':u≤94):ridgeTop u=292:=by
 interval_cases u<;>decide

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.ridge_empty(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets):ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=by
 intro B l σ hg P ht
 have hs:Speeds B l 296 123:=hg.speed
 have hsub:incident P (hits f jets H) jets⊆f.labels:=incident_sub.trans a.incidence.inside
 rcases ht.charge with ⟨h,he⟩|⟨h,_,⟨Q,hQ,hq,htan⟩,he⟩
 · have h₀:Trace B P (incident P (hits f jets H) jets) jets l 296 123 190000:=by
    refine⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun h'=>h.excess ?_⟩
    exact cap_mono h' (fun _=>le_rfl)
     (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (coeff_nonneg h.dim_eq.le))
   exact Frob.Curve.curve_exit g.supply hsub h₀ hs Dp Dp he
 exact Frob.speed_exit g.supply hsub h Dp hs Dp Dp
  he hq htan Frob.Bands.residue_estimate



theorem Leading.ridge_cost(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:Raw.index H≤102)
  (hs:(occupancy 7619 3284 H.totalDegree (Raw.index H) 0 0 0 7619:ℚ)< midShortSum)
  (h₀:0<n)
  (he:ThinLicensed 144500 63000 H.totalDegree (Raw.index H) 0 0 0 n 6160000000 midLongSum):
  (hits f jets H).card<n:=
 a.incidence.thin_clear g (Prior.none _ _ _ _ _) (by simp) (a.access_all g fit)
  a.box le_rfl h₀ a.active a.degree hu (a.ridge_empty g) hs he

theorem Leading.ridge_bound(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (h:65≤Raw.index H):Raw.index H≤92∧ridgeTop (Raw.index H)<H.totalDegree:=by
 have hu:=a.limit94 g fit
 have hb:ridgeTop (Raw.index H)<H.totalDegree:=by
  by_contra! hle
  obtain⟨hs,he⟩:=ridgeTable h hu hle a.incidence.index_le
  have hc:=a.ridge_cost g fit (by omega) hs (n:=thinAllowance (Raw.index H))
   (by unfold thinAllowance;omega) he
  exact a.many.not_ge hc.le
 refine⟨?_,hb⟩
 by_contra! hi
 rw[ridgeLast hi hu] at hb
 exact a.degree.not_gt hb

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Layers Raw Census Finset Contact
variable{b u i n r t z B c:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def plainTop(u:ℕ):=([292,292,292,292,292,292,292,292,292,292,278,260,245,232,222,212,204,197,191,186,181,177,174,171,168,166,164,162,160,158,156,155,153,152,151]:List ℕ)[u-5]?.getD 150

def plainGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (39< i)
 | i,R::Rs=>decide (coupledLight 151 i r t z) && broadCover r t z (plainTop i) i (c*i*1000000000000) 151 R && plainGrid r t z c (i+1) Rs

theorem plainGrid.sound{R:List (List Window)}(ht:plainGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤plainTop u)(hu:5≤u)(hu':u≤39)(hl:151≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  DeepLicensed 144500 63000 b u r t z (c*u*1000000000000) 7729500000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[plainGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[plainGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound hl,broadCover.sound ht.1.2 hl hb (by omega)⟩
  exact ih ht.2 hlt


def plainRows:List (List Window):=[
[⟨151,292,6000,11640,7189079141,1,1⟩],
[⟨151,292,6000,11640,8817351171,1,1⟩],
[⟨151,292,6000,11640,10475146051,1,1⟩],
[⟨151,278,6000,11080,11859481861,1,1⟩,⟨279,292,11120,11640,12169191278,1,1⟩],
[⟨151,261,6000,10400,13100000070,1,1⟩,⟨262,292,10440,11640,13905652551,1,1⟩],
[⟨151,246,6000,9800,14304555955,1,1⟩,⟨247,292,9840,11640,15690268969,1,1⟩],
[⟨151,235,6000,9360,15562951402,1,1⟩,⟨236,292,9400,11640,17528403625,1,1⟩],
[⟨151,225,6000,8960,16803219749,1,1⟩,⟨226,282,9000,11240,19048102388,1,1⟩,⟨283,292,11280,11640,19425064567,1,1⟩],
[⟨151,216,6000,8600,18034518720,1,1⟩,⟨217,265,8640,10560,20231548191,1,1⟩,⟨266,292,10600,11640,21384915741,1,1⟩],
[⟨151,209,6000,8320,19319451535,1,1⟩,⟨210,250,8360,9960,21393667543,1,1⟩,⟨251,274,10000,10920,22558466477,1,1⟩,⟨275,286,10960,11400,23129422751,1,1⟩,⟨287,292,11440,11640,23412285497,1,1⟩],
[⟨151,203,6000,8080,20629720217,1,1⟩,⟨204,238,8120,9480,22611395702,1,1⟩,⟨239,258,9520,10280,23704858087,1,1⟩,⟨259,268,10320,10680,24242542538,1,1⟩,⟨269,273,10720,10880,24509297468,1,1⟩,⟨274,276,10920,11000,24668708541,1,1⟩,⟨277,277,11040,11040,24721740656,1,1⟩,⟨278,278,11080,11080,24774720878,1,1⟩],
[⟨151,198,6000,7880,21979578206,1,1⟩,⟨199,228,7920,9080,23867584615,1,1⟩,⟨229,244,9120,9720,24845793664,1,1⟩,⟨245,253,9760,10080,25388425005,1,1⟩,⟨254,257,10120,10240,25627955861,1,1⟩,⟨258,259,10280,10320,25747356361,1,1⟩,⟨260,260,10360,10360,25806966858,1,1⟩],
[⟨151,193,6000,7680,23314014065,1,1⟩,⟨194,219,7720,8720,25123727839,1,1⟩,⟨220,233,8760,9280,26074349380,1,1⟩,⟨234,240,9320,9560,26544159098,1,1⟩,⟨241,243,9600,9680,26744451280,1,1⟩,⟨244,244,9720,9720,26811078554,1,1⟩,⟨245,245,9760,9760,26877638283,1,1⟩],
[⟨151,189,6000,7520,24707565398,1,1⟩,⟨190,211,7560,8400,26392317268,1,1⟩,⟨212,222,8440,8840,27217954870,1,1⟩,⟨223,228,8880,9080,27664099450,1,1⟩,⟨229,230,9120,9160,27812188560,1,1⟩,⟨231,232,9200,9240,27959973089,1,1⟩],
[⟨151,185,6000,7360,26093526079,1,1⟩,⟨186,204,7400,8120,27687650195,1,1⟩,⟨205,214,8160,8520,28512357970,1,1⟩,⟨215,218,8560,8680,28839740595,1,1⟩,⟨219,220,8720,8760,29002920336,1,1⟩,⟨221,221,8800,8800,29084384826,1,1⟩,⟨222,222,8840,8840,29165766665,1,1⟩],
[⟨151,182,6000,7240,27561710166,1,1⟩,⟨183,198,7280,7880,29025861133,1,1⟩,⟨199,206,7920,8200,29747882582,1,1⟩,⟨207,210,8240,8360,30106591511,1,1⟩,⟨211,211,8400,8400,30196038247,1,1⟩,⟨212,212,8440,8440,30285394420,1,1⟩],
[⟨151,179,6000,7120,29032605336,1,1⟩,⟨180,193,7160,7680,30424933129,1,1⟩,⟨194,200,7720,7960,31113013302,1,1⟩,⟨201,203,8000,8080,31406379370,1,1⟩,⟨204,204,8120,8120,31503971623,1,1⟩],
[⟨151,176,6000,7000,30504258877,1,1⟩,⟨177,188,7040,7480,31797672996,1,1⟩,⟨189,194,7520,7720,32438152885,1,1⟩,⟨195,196,7760,7800,32650784123,1,1⟩,⟨197,197,7840,7840,32756942833,1,1⟩],
[⟨151,174,6000,6920,32091624965,1,1⟩,⟨175,184,6960,7320,33255490351,1,1⟩,⟨185,188,7360,7480,33717679095,1,1⟩,⟨189,190,7520,7560,33948093283,1,1⟩,⟨191,191,7600,7600,34063134360,1,1⟩],
[⟨151,172,6000,6840,33693226584,1,1⟩,⟨173,181,6880,7200,34821061398,1,1⟩,⟨182,184,7240,7320,35194789054,1,1⟩,⟨185,185,7360,7360,35319129893,1,1⟩,⟨186,186,7400,7400,35443355273,1,1⟩],
[⟨151,170,6000,6760,35307795273,1,1⟩,⟨171,177,6800,7040,36250667324,1,1⟩,⟨178,180,7080,7160,36652853626,1,1⟩,⟨181,181,7200,7200,36786672343,1,1⟩],
[⟨151,168,6000,6680,36933942833,1,1⟩,⟨169,174,6720,6920,37800378733,1,1⟩,⟨175,176,6960,7000,38088152272,1,1⟩,⟨177,177,7040,7040,38231850939,1,1⟩],
[⟨151,166,6000,6600,38570171385,1,1⟩,⟨167,172,6640,6840,39496831703,1,1⟩,⟨173,173,6880,6880,39650814245,1,1⟩,⟨174,174,6920,6920,39804669197,1,1⟩],
[⟨151,165,6000,6560,40380097592,1,1⟩,⟨166,169,6600,6720,41039591454,1,1⟩,⟨170,170,6760,6760,41204131629,1,1⟩,⟨171,171,6800,6800,41368541670,1,1⟩],
[⟨151,163,6000,6480,42042431261,1,1⟩,⟨164,167,6520,6640,42745234626,1,1⟩,⟨168,168,6680,6680,42920599911,1,1⟩],
[⟨151,162,6000,6440,43897311836,1,1⟩,⟨163,165,6480,6560,44457883478,1,1⟩,⟨166,166,6600,6600,44644472047,1,1⟩],
[⟨151,160,6000,6360,45580251019,1,1⟩,⟨161,163,6400,6480,46175693653,1,1⟩,⟨164,164,6520,6520,46373905015,1,1⟩],
[⟨151,159,6000,6320,47475876552,1,1⟩,⟨160,161,6360,6400,47896749234,1,1⟩,⟨162,162,6440,6440,48106984010,1,1⟩],
[⟨151,158,6000,6280,49396275343,1,1⟩,⟨159,159,6320,6320,49619068829,1,1⟩,⟨160,160,6360,6360,49841728553,1,1⟩],
[⟨151,157,6000,6240,51340611085,1,1⟩,⟨158,158,6280,6280,51576098038,1,1⟩],
[⟨151,155,6000,6160,53059279678,1,1⟩,⟨156,156,6200,6200,53307996744,1,1⟩],
[⟨151,154,6000,6120,55035278360,1,1⟩,⟨155,155,6160,6160,55297498337,1,1⟩],
[⟨151,153,6000,6080,57032008135,1,1⟩],
[⟨151,152,6000,6040,59048450281,1,1⟩],
[⟨151,151,6000,6000,61083548742,1,1⟩]]


set_option maxHeartbeats 68000000 in
theorem plainReady:plainGrid 0 0 0 2069 5 plainRows=true:=by decide+kernel

theorem plainFirst{u:ℕ}(hu:5≤u)(hu':u≤14):plainTop u=292:=by
 interval_cases u<;>decide

end Aster71.Tests
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
theorem Leading.plain_cost(a:Leading ρ f E F H 2069)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hn:0<n)
  (cheap:(occupancy 7619 3284 H.totalDegree (Raw.index H) 0 0 0 7619:ℚ)< midShortSum)
  (bound:DeepLicensed 144500 63000 H.totalDegree (Raw.index H) 0 0 0 n 7729500000 midLongSum):
  (hits f jets H).card<n:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 by_contra! hx'
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hx'
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  Dp cheap
 have fee:(0:ℚ)<7729500000:=by norm_num
 refine DeepLicensed.deny bound g.supply (Prior.none _ _ _ _ _)
  h.toTypeCap a.active hd (a.access_all g fit) fee
  (hS.trans h.inside) hs (card_pos.mp (by rw[hs];exact hn))
  (fun _ _=>by simp) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb' e ho hw'
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb'.mid_scene g.rates Dp hj ho hw' fee.le ?_
 exact hb'.broad_solid g.rates g.properties hj a.box le_rfl
  ⟨V,hV,hdeg.trans Dp,hsf,hv⟩

theorem Leading.plain_floor(a:Leading ρ f E F H 2069)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hl:5≤Raw.index H)(hu:Raw.index H≤39)(hb:151≤H.totalDegree):
  15≤Raw.index H∧plainTop (Raw.index H)<H.totalDegree:=by
 have hh:plainTop (Raw.index H)<H.totalDegree:=by
  by_contra! he
  obtain⟨hs,hc⟩:=plainGrid.sound plainReady hl he hl hu hb
  have hx:=a.plain_cost g fit (n:=2069*Raw.index H*1000000000000) (by omega) hs hc
  exact a.many.not_ge hx.le
 refine⟨?_,hh⟩
 by_contra! low
 rw[plainFirst hl (by omega)] at hh
 exact a.degree.not_gt hh

end Aster71.Contact.Entry
end
