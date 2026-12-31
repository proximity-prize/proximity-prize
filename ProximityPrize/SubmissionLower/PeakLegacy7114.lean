import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Defs
import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.Sky020
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.RibbonPort
import ProximityPrize.SubmissionLower.Sky056
import ProximityPrize.SubmissionLower.CramerForm
import ProximityPrize.SubmissionLower.RevisedPick
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakAllocation7114
import ProximityPrize.SubmissionLower.Axis52
import ProximityPrize.SubmissionLower.PeakCoupons7114
import ProximityPrize.SubmissionLower.PeakSorted7114
import ProximityPrize.SubmissionLower.AxisJoint
import ProximityPrize.SubmissionLower.PeakCoast7117
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.RibbonCues
import ProximityPrize.SubmissionLower.RibbonCues1
import ProximityPrize.SubmissionLower.RibbonCues2
import ProximityPrize.SubmissionLower.RibbonCues3
import ProximityPrize.SubmissionLower.RibbonCues4
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Koala29.Cramer
set_option autoImplicit false
section
open Finset
open scoped Classical
section
set_option maxHeartbeats 2700000
def price:ℕ→ℚ→ℚ
 | 0,_=>0
 | k+1,x=>(83839*x+(129842+x)*price k x)/(46003+x)

theorem price_mono{x y:ℚ}(hx:0≤x)(hy:x≤y){k:ℕ}(hk:k≤2):
  price k x≤price k y:=by
 have h₁:0<46003+x:=by linarith
 have h₂:0<46003+y:=by linarith
 have h₃:=hx.trans hy
 have h₄:=sub_nonneg.mpr hy
 interval_cases k
 · simp[price]
 · simp only[price,mul_zero,add_zero]
   rw[div_le_div_iff₀ h₁ h₂]
   linarith
 · simp only[price,mul_zero,add_zero]
   field_simp
   linarith only[h₄,mul_nonneg h₄ hx,mul_nonneg h₄ h₃,
    mul_nonneg (mul_nonneg h₄ hx) h₃]

theorem price_low{x:ℚ}(hx:2≤x){k:ℕ}(hk:k<3):
  1≤price (k+1) x:=by
 have hp:0≤price k x:=(show 0≤price k 0 by
  interval_cases k<;>norm_num[price]).trans (price_mono (by norm_num) (by linarith) (by omega))
 rw[price,le_div_iff₀ (by linarith)]
 linarith only[hx,mul_nonneg (show 0≤129842+x by linarith) hp]

theorem price_high{x:ℚ}(hx:0≤x)(hy:x≤132302){k:ℕ}(hk:k≤3):
  price k x≤300000:=by
 by_cases hk₂:k≤2
 · apply(price_mono hx hy hk₂).trans
   interval_cases k<;>norm_num[price]
 have h₁:0<46003+x:=by linarith
 rw[show k=3 by omega]
 simp only[price,mul_zero,add_zero]
 field_simp
 have hq:=mul_nonneg (show 0≤48483*x+3962313135 by linarith) (sq_nonneg (x-70000))
 linarith only[hx,hq]

def bonus(k j:ℕ):=price k (132302-(j:ℚ))
theorem bonus_mono{k i j:ℕ}(hk:k<3)(hi:i≤j)(hj:j≤132300):
  bonus k j≤bonus k i:=by
 have h₁:(i:ℚ)≤j:=by exact_mod_cast hi
 have h₂:(j:ℚ)≤132300:=by exact_mod_cast hj
 exact price_mono (by linarith) (by linarith) (by omega)

theorem recurrence{k j:ℕ}(hj:j≤132300):
  (262144-(j:ℚ))*bonus k j+83839*(132302-j) =
   (178305-(j:ℚ))*bonus (k+1) j:=by
 have h₂:(j:ℚ)≤132300:=by exact_mod_cast hj
 unfold bonus
 rw[price]
 have h₁:0<46003+(132302-(j:ℚ)):=by linarith
 field_simp
 ring

theorem charge{k j u s:ℕ}(hj:j≤132300)(hu:u≤(132302-j)*s):
  ((262144-j:ℕ):ℚ)*(u+bonus k j*s) ≤
  ((178305-j:ℕ):ℚ)*(u+bonus (k+1) j*s):=by
 rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
 push_cast
 have h:(u:ℚ)≤(132302-j)*s:=by
  have h₀:(u:ℚ)≤((132302-j:ℕ):ℚ)*(s:ℚ):=by exact_mod_cast hu
  rw[Nat.cast_sub (by omega)] at h₀
  exact h₀
 linarith only[h,congrArg (fun z:ℚ=>z*s) (recurrence (k:=k) hj)]

variable{α ι:Type*}{T G:Finset α}{I J:Finset ι}
variable{k j₀ e t:ℕ}{hit:α→ι→ Prop}

def Node(hit:α→ι→ Prop)(I:Finset ι)(e:ℕ):
  ℕ→Finset α→ℕ→ℕ→ Prop
 | 0,T,t,_=>T.card≤t
 | k+1,T,t,j₀=> ∃G:Finset α,G⊆T∧T.card≤G.card+t ∧
   (G.card≤1∨ ∃J:Finset ι,J⊆I∧j₀≤J.card∧J.card≤132300 ∧
    ∀i∈I \ J, ∃u:ℕ,u+T.card≤t+G.card∧u≤(132302-J.card)*e ∧
     Node hit I e k (G.filter fun z=>hit z i) u J.card)

private theorem incidence(hn:I.card=262144)(hJ:J⊆I)
  (hm:∀z∈G,178305≤(I.filter (hit z)).card)
  {c:ℚ}(hc:∀i∈I \ J,((G.filter fun z=>hit z i).card:ℚ)≤c):
  ((178305-J.card:ℕ):ℚ)*G.card≤((262144-J.card:ℕ):ℚ)*c:=by
 have row (z:α) (hz:z∈G):
   178305-J.card≤((I \ J).filter (hit z)).card:=by
  have hinc:I.filter (hit z)⊆((I \ J).filter (hit z)) ∪ J:=by
   intro i hi
   obtain⟨hi,hh⟩:=mem_filter.mp hi
   by_cases h:i∈J
   · exact mem_union_right _ h
   exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,hh⟩)
  have h:=(hm z hz).trans ((card_le_card hinc).trans (card_union_le _ _))
  omega
 have hsum:(178305-J.card)*G.card≤ ∑i∈I \ J,(G.filter fun z=>hit z i).card:=calc
  _= ∑_∈G,(178305-J.card):=by rw[sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈G,((I \ J).filter (hit z)).card:=sum_le_sum row
  _= ∑i∈I \ J,(G.filter fun z=>hit z i).card:=by
   simp only[card_filter]
   rw[sum_comm]
 have he:((178305-J.card:ℕ):ℚ)*G.card ≤
   ∑i∈I \ J,((G.filter fun z=>hit z i).card:ℚ):=by exact_mod_cast hsum
 apply he.trans
 simpa only[sum_const,nsmul_eq_mul,card_sdiff_of_subset hJ,hn] using
  (sum_le_sum hc: ∑i∈I \ J,((G.filter fun z=>hit z i).card:ℚ)≤ ∑_∈I \ J,c)

def limit(k j:ℕ):=if k=3 then (300000:ℚ) else bonus k j

private theorem basic{k j i:ℕ}(hk:k<3)(hj:j≤132300)(hi:i≤j):
  bonus (k+1) j≤limit (k+1) i:=by
 unfold limit
 split
 · have h:(j:ℚ)≤132300:=by exact_mod_cast hj
   exact price_high (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℚ) j)]) (by omega)
 · exact bonus_mono (by omega) hi hj

theorem count(hn:I.card=262144)(he:0<e)
  (hk:k≤3)(hj:j₀≤132300)
  (hm:∀z∈T,178305≤(I.filter (hit z)).card)
  (h:Node hit I e k T t j₀):
  (T.card:ℚ)≤t+limit k j₀*e:=by
 induction k generalizing T t j₀ with
 | zero=>
  simp only[Node] at h
  simp[limit,bonus,price]
  exact_mod_cast h
 | succ k ih=>
  have hk':k<3:=by omega
  rw[Node] at h
  obtain⟨G,hG,hgood,hr⟩:=h
  have he':(1:ℚ)≤e:=by exact_mod_cast he
  rcases hr with hsmall | ⟨J,hJ,hu,hv,hnodes⟩
  · have h:(j₀:ℚ)≤132300:=by exact_mod_cast hj
    have h₁:1≤limit (k+1) j₀:=
     (price_low (by linarith:2≤132302-(j₀:ℚ)) hk').trans (basic hk' hj le_rfl)
    have ht:(T.card:ℚ)≤t+1:=by exact_mod_cast (show T.card≤t+1 by omega)
    linarith only[ht,one_le_mul_of_one_le_of_one_le h₁ he']
  let u:=min (t+G.card-T.card) ((132302-J.card)*e)
  have h₀:u≤(132302-J.card)*e:=min_le_right .. 
  have h₁:u+T.card≤t+G.card:=by unfold u;omega
  have h₂ (i:ι) (hi:i∈I \ J):
    ((G.filter fun z=>hit z i).card:ℚ)≤(u:ℚ)+bonus k J.card*e:=by
   obtain⟨v,hv₁,hv₂,hn'⟩:=hnodes i hi
   have hv₃:v≤u:=by unfold u;omega
   have hq:=ih hk'.le hv (fun z hz=>hm z (hG (mem_filter.mp hz).1)) hn'
   rw[limit,if_neg hk'.ne] at hq
   exact hq.trans (add_le_add (by exact_mod_cast hv₃) le_rfl)
  have hs:=incidence hn hJ (fun z hz=>hm z (hG hz)) h₂
  have hp:0<((178305-J.card:ℕ):ℚ):=by exact_mod_cast (show 0<178305-J.card by omega)
  have hv':=le_of_mul_le_mul_left (hs.trans (charge hv h₀)) hp
  have hu':(u:ℚ)+T.card≤(t:ℚ)+G.card:=by exact_mod_cast h₁
  have hh:=mul_le_mul_of_nonneg_right (basic hk' hv hu) (Nat.cast_nonneg (α:=ℚ) e)
  linarith only[hu',hh,hv']

theorem capped(hn:I.card=262144)(he:0<e)(hk:k≤3)
  (hm:∀z∈T,178305≤(I.filter (hit z)).card)
  (ht:t≤132302*e)(h:Node hit I e k T t 0):
  T.card≤432302*e:=by
 have h₁:=count hn he hk Dp hm h
 have h₂:limit k 0≤300000:=by
  unfold limit
  split
  · exact le_rfl
  · exact price_high (by norm_num) (by norm_num) hk
 have h₃:(t:ℚ)≤132302*(e:ℚ):=by exact_mod_cast ht
 have h₄:=mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℚ) e)
 have h₅:(T.card:ℚ)≤432302*(e:ℚ):=by linarith only[h₁,h₃,h₄]
 exact_mod_cast h₅

theorem bill{a b:ℕ}(h:T.card≤432302*(a+2130706433*b)):
  T.card≤500000*a+1000000000000000*b:=by omega

end
section
variable{α ι:Type*}{T G:Finset α}{I J:Finset ι}
variable{k j₀ e t:ℕ}{hit:α→ι→ Prop}
set_option maxHeartbeats 2700000
/-- The integer rank function records the original affine equations and the
constant hit rows indexed by the current node. -/
structure Rule(hit:α→ι→ Prop) (I:Finset ι) (e D:ℕ)
  (rank:Finset ι→α→ℕ)(U:Finset α):Prop where
 grow:∀S i z,rank S z≤rank (insert i S) z∧rank (insert i S) z≤rank S z+1
 flat:∀S W i z,S⊆W→ rank (insert i S) z=rank S z →
  rank (insert i W) z=rank W z
 proper:∀S⊆I, ∀z∈U,(∀i∈S,hit z i)→ rank S z<D
 stable:∀S⊆I, ∀z∈U,(∀i∈S,hit z i)→ ∀i∈I,
  rank (insert i S) z=rank S z→hit z i
 unique:∀S⊆I, ∀G⊆U,(∀z∈G, ∀i∈S,hit z i) →
  1<G.card→ S.card≤132300
 minor:∀S⊆I,S.card≤132301→ ∀z∈U, ∀B⊆U,
  (∀x∈B,rank S x<rank S z)→B.card≤(132302-S.card)*e

variable{D:ℕ}{rank:Finset ι→α→ℕ}{U S₀ B:Finset α}
variable{S P:Finset ι}


private theorem rank_eq(h:Rule hit I e D rank U)(z:α)
  (hP:S⊆P)(hJ:S⊆J)
  (hs:∀i∈J,rank (insert i S) z=rank S z):
  rank (P ∪ J) z=rank P z:=by
 suffices ∀A:Finset ι,A⊆J→ rank (P ∪ A) z=rank P z from this J (Subset.refl _)
 intro A
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert a A ha ih=>
  intro hA
  rw[union_insert,h.flat S _ a z (hP.trans subset_union_left) (hs a (hA (mem_insert_self _ _)))]
  exact ih ((subset_insert ..).trans hA)

private theorem rank_enlarge(h:Rule hit I e D rank U)
  (hJ:S⊆J)(hG:∀z∈G, ∀i∈J,rank (insert i S) z=rank S z)
  (a:ι)(z:α)(hz:z∈G):
  rank (insert a J) z=rank (insert a S) z:=by
 have e:=rank_eq h z (subset_insert a S) hJ (hG z hz)
 rwa[insert_union,union_eq_right.mpr hJ] at e


private theorem drop_bound(h:Rule hit I e D rank U){r:ℕ}
  (hs:S⊆I)(hn:S.card≤132301)
  (hw:∃z∈U,rank S z=r)
  (hB:B⊆U)(hT:T⊆U)(hdis:Disjoint B T)
  (hrB:∀z∈B,rank S z<r)(hrT:∀z∈T,rank S z<r):
  B.card+T.card≤(132302-S.card)*e:=by
 obtain⟨z,hz,hr⟩:=hw
 rw[←card_union_of_disjoint hdis]
 apply h.minor S hs hn z hz _ (union_subset hB hT)
 rw[hr]
 intro x hx
 exact(mem_union.mp hx).elim (hrB x) (hrT x)

private theorem assemble(h:Rule hit I e D rank U)(k r:ℕ)
  (hd:r+k=D)(hs:S⊆I)(hn:S.card≤132301)
  (hw:∃z∈U,rank S z=r)
  (hB:B⊆U)(hT:T⊆U)(hdis:Disjoint B T)
  (hrB:∀z∈B,rank S z<r)(hrT:∀z∈T,rank S z≤r)
  (hh:∀z∈T, ∀i∈S,hit z i)
  (hp:P⊆I)
  (hP:∀z∈T, ∀i∈P,rank (insert i S) z=rank S z)
  (ht:(132302-S.card)*e≤t+B.card):
  Node hit I e k T t P.card:=by
 induction k generalizing r S T B P t with
 | zero=>
  rw[Node]
  have ha:=drop_bound h hs hn hw hB hT hdis hrB
   (fun z hz=>(h.proper S hs z (hT hz) (hh z hz)).trans_eq (by omega))
  omega
 | succ k ih=>
  let G:=T.filter fun z=>rank S z=r
  let E:=T \ G
  have hGT:G⊆T:=filter_subset _ _
  have hET:E⊆T:=sdiff_subset
  have hrG (z:α) (hz:z∈G):rank S z=r:=(mem_filter.mp hz).2
  have hrE (z:α) (hz:z∈E):rank S z<r:=
   lt_of_le_of_ne (hrT z (hET hz)) (fun h=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hET hz,h⟩))
  have hBE:Disjoint B E:=hdis.mono_right hET
  have hbound:=drop_bound h hs hn hw hB (hET.trans hT) hBE hrB hrE
  have hcard:T.card=E.card+G.card:=(card_sdiff_add_card_eq_card hGT).symm
  have hcost:E.card≤t:=by omega
  rw[Node]
  refine⟨G,hGT,by omega,?_⟩
  by_cases hsmall:G.card≤1
  · exact Or.inl hsmall
  let J:=I.filter fun i=> ∀z∈G,rank (insert i S) z=rank S z
  have hJI:J⊆I:=filter_subset _ _
  have hPJ:P⊆J:=fun i hi=>
   mem_filter.mpr ⟨hp hi,fun z hz=>hP z (hGT hz) i hi⟩
  have hSJ:S⊆J:=fun i hi=>
   mem_filter.mpr ⟨hs hi,fun _ _=>by rw[insert_eq_of_mem hi]⟩
  have hflat (z:α) (hz:z∈G) (i:ι) (hi:i∈J):
    rank (insert i S) z=rank S z:=(mem_filter.mp hi).2 z hz
  have hall (z:α) (hz:z∈G) (i:ι) (hi:i∈J):hit z i:=
   h.stable S hs z (hT (hGT hz)) (hh z (hGT hz)) i (hJI hi) (hflat z hz i hi)
  have hJ:=h.unique J hJI G (hGT.trans hT) hall (by omega)
  refine Or.inr ⟨J,hJI,card_le_card hPJ,hJ,?_⟩
  intro i hi
  obtain⟨hiI,hiJ⟩:=mem_sdiff.mp hi
  have hfail:¬ ∀z∈G,rank (insert i S) z=rank S z:=
   fun he=>hiJ (mem_filter.mpr ⟨hiI,he⟩)
  push Not at hfail
  obtain⟨w,hwG,hwne⟩:=hfail
  have hwU:w∈U:=hT (hGT hwG)
  have hwr:rank (insert i S) w=r+1:=by
   have:=h.grow S i w
   have:=hrG w hwG
   omega
  let V:=G.filter fun z=>hit z i
  have hVG:V⊆G:=filter_subset _ _
  have hVU:V⊆U:=(hVG.trans hGT).trans hT
  have hVI (z:α) (hz:z∈V):hit z i:=(mem_filter.mp hz).2
  have hnext (z:α) (hz:z∈V):rank (insert i S) z≤r+1:=
   (h.grow S i z).2.trans_eq (by rw[hrG z (hVG hz)])
  have hits (z:α) (hz:z∈V) (a:ι) (ha:a∈insert i J):hit z a:=by
   rcases mem_insert.mp ha with rfl|ha
   · exact hVI z hz
   exact hall z (hVG hz) a ha
  by_cases fresh:(132302-J.card)*e≤t-E.card
  · refine⟨(132302-J.card)*e,by omega,le_rfl,?_⟩
    have hjcard:=card_insert_le i J
    have hlarge:=rank_enlarge h hSJ hflat i
    have hmono:J.card≤(insert i J).card:=card_le_card (subset_insert ..)
    exact ih (B:=∅) (S:=insert i J) (T:=V) (P:=J) (r+1) (by omega)
     (insert_subset hiI hJI) (by omega)
     ⟨w,hwU,(hlarge w hwG).trans hwr⟩ (empty_subset _) hVU (by simp)
     (by simp) (fun z hz=>(hlarge z (hVG hz)).trans_le (hnext z hz))
     hits hJI (fun z hz a ha=>by rw[insert_eq_of_mem (mem_insert_of_mem ha)])
     (by rw[card_empty,add_zero];exact Nat.mul_le_mul_right e (by omega))
  refine⟨t-E.card,by omega,by omega,?_⟩
  have hscard:=card_insert_le i S
  have hsmono:S.card≤J.card:=card_le_card hSJ
  have hnew:Disjoint (B ∪ E) V:=by
   rw[disjoint_union_left]
   exact⟨hdis.mono_right (hVG.trans hGT),Finset.sdiff_disjoint.mono_right hVG⟩
  have hdrop (z:α) (hz:z∈B ∪ E):rank (insert i S) z<r+1:=by
   have he:=(mem_union.mp hz).elim (hrB z) (hrE z)
   exact lt_of_le_of_lt (h.grow _ _ _).2 (Nat.succ_lt_succ he)
  have hbnd:(132302-(insert i S).card)*e≤t-E.card+(B∪E).card:=by
   rw[card_union_of_disjoint hBE]
   have hmono:S.card≤(insert i S).card:=card_le_card (subset_insert ..)
   exact(Nat.mul_le_mul_right e (show 132302-(insert i S).card≤132302-S.card by omega)).trans
    (by omega)
  exact ih (B:=B∪E) (S:=insert i S) (T:=V) (P:=J) (r+1) (by omega)
   (insert_subset hiI hs) (by omega)
   ⟨w,hwU,hwr⟩ (union_subset hB (hET.trans hT)) hVU hnew hdrop hnext
   (fun z hz a ha=>hits z hz a ((insert_subset_insert i hSJ) ha)) hJI
   (fun z hz a ha=>h.flat S _ a z (subset_insert ..) (hflat z (hVG hz) a ha))
   hbnd

theorem Rule.card(h:Rule hit I e D rank U)
  (hn:I.card=262144)(he:0<e)
  (hm:∀z∈U,178305≤(I.filter (hit z)).card)
  (hbase:∀z∈U,D≤rank ∅ z+3):
  U.card≤432302*e:=by
 by_cases hz:U= ∅
 · rw[hz,card_empty]
   exact Nat.zero_le _
 obtain⟨z,hz,hmax⟩:=exists_max_image U (rank ∅) (nonempty_iff_ne_empty.mpr hz)
 have hp:=h.proper ∅ (empty_subset _) z hz (by simp)
 let r:=rank ∅ z
 have hk:D-r≤3:=by have:=hbase z hz;unfold r;omega
 refine capped hn he hk hm (t:=132302*e) le_rfl ?_
 exact assemble h (S:=∅) (T:=U) (P:=∅) (B:=∅) (D-r) r
  (Nat.add_sub_of_le hp.le) (empty_subset _) (by simp)
  ⟨z,hz,rfl⟩ (empty_subset _) (Subset.refl _) (by simp) (by simp) hmax
  (by simp) (empty_subset _) (by simp) (by simp)


theorem Rule.total(h:Rule hit I e D rank U)
  (hn:I.card=262144)(he:0<e)
  (hm:∀z∈U,178305≤(I.filter (hit z)).card)
  (hbase:∀z∈U,D≤rank ∅ z+3)
  (ha:T.card≤U.card+e):
  T.card≤432303*e:=by
 have hq:=h.card hn he hm hbase
 omega

theorem Rule.pay{a b:ℕ}(h:Rule hit I (a+2130706433*b) D rank U)
  (hn:I.card=262144)(he:0<a+2130706433*b)
  (hm:∀z∈U,178305≤(I.filter (hit z)).card)
  (hbase:∀z∈U,D≤rank ∅ z+3)
  (ha:T.card≤U.card+(a+2130706433*b)):
  T.card≤500000*a+1000000000000000*b:=by
 have hq:=h.total hn he hm hbase ha
 omega

end
section
set_option maxHeartbeats 1400000
/-- Rank of the original affine equations together with the selected hit rows. -/
def rowRank(F:Type*)[Field F]{α κ ι V:Type*} [AddCommGroup V][Module F V]
  (original:α→κ→V)(hitRow:ι→V)(S:Finset ι)(z:α):ℕ:=
 Module.finrank F (Submodule.span F (Set.range (original z) ∪ hitRow '' (S:Set ι)))

section
variable{F α κ ι V W:Type*} [Field F][AddCommGroup V][Module F V]
 [FiniteDimensional F V][AddCommGroup W][Module F W]{I:Finset ι}{U:Finset α}
 {e:ℕ}{hit:α→ι→ Prop}
variable(original:α→κ→V)(hitRow:ι→V)

private def rowSpace(F:Type*)[Field F][Module F V](original:α→κ→V)
  (hitRow:ι→V)(S:Finset ι)(z:α):Submodule F V:=
 Submodule.span F (Set.range (original z) ∪ hitRow '' (S:Set ι))

theorem rowRank_empty(F:Type*)[Field F][Module F V](z:α):
  rowRank F original hitRow ∅ z =
  Module.finrank F (Submodule.span F (Set.range (original z))):=by
 have he:((∅ : Finset ι):Set ι)= ∅ := by ext;simp
 rw[rowRank,he,Set.image_empty,Set.union_empty]

private theorem rowRank_insert(F:Type*)[Field F][Module F V][FiniteDimensional F V]
  (S:Finset ι)(i:ι)(z:α):
  rowRank F original hitRow (insert i S) z =
   if hitRow i∈rowSpace F original hitRow S z then rowRank F original hitRow S z
   else rowRank F original hitRow S z+1:=by
 change Module.finrank F (rowSpace F original hitRow (insert i S) z)=_
 have he:rowSpace F original hitRow (insert i S) z =
   rowSpace F original hitRow S z⊔Submodule.span F {hitRow i}:=by
  unfold rowSpace
  rw[coe_insert,Set.image_insert_eq,Set.union_insert,Submodule.span_insert,sup_comm]
 rw[he]
 split
 · next h=>rw[sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)];rfl
 · next h=>exact Submodule.finrank_sup_span_singleton h

private theorem rowRank_flat(F:Type*)[Field F][Module F V][FiniteDimensional F V]
  (S:Finset ι)(i:ι)(z:α):
  rowRank F original hitRow (insert i S) z=rowRank F original hitRow S z↔
   hitRow i∈rowSpace F original hitRow S z:=by
 rw[rowRank_insert]
 split<;>simp_all

/-- A nonzero solution functional annihilates every selected row. -/
theorem row_rule(test:α→V →ₗ[F] W)(hne:∀z∈U,test z≠0)
  (horig:∀z∈U, ∀r,test z (original z r)=0)
  (hiff:∀z∈U, ∀i∈I,hit z i↔test z (hitRow i)=0)
  (hu:∀S⊆I, ∀G⊆U,(∀z∈G, ∀i∈S,hit z i) →
   1<G.card→ S.card≤132300)
  (hm:∀S⊆I,S.card≤132301→ ∀z∈U, ∀B⊆U,
   (∀x∈B,rowRank F original hitRow S x<rowRank F original hitRow S z) →
   B.card≤(132302-S.card)*e):
  Rule hit I e (Module.finrank F V) (rowRank F original hitRow) U:=by
 have hker:∀S⊆I, ∀z∈U,(∀i∈S,hit z i) →
   rowSpace F original hitRow S z≤LinearMap.ker (test z):=by
  intro S hS z hz hh
  apply Submodule.span_le.mpr
  rintro _ (⟨r,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact horig z hz r
  · exact(hiff z hz i (hS hi)).mp (hh i hi)
 refine⟨?_,?_,?_,?_,hu,hm⟩
 · intro S i z
   rw[rowRank_insert]
   split<;>omega
 · intro S T i z hST heq
   apply(rowRank_flat ..).mpr
   have hle:rowSpace F original hitRow S z≤rowSpace F original hitRow T z:=
    Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hST))
   exact hle ((rowRank_flat ..).mp heq)
 · intro S hS z hz hh
   apply Submodule.finrank_lt
   intro he
   apply hne z hz
   apply LinearMap.ker_eq_top.mp
   exact top_unique (he ▸ hker S hS z hz hh)
 · intro S hS z hz hh i hi heq
   apply(hiff z hz i hi).mpr
   exact hker S hS z hz hh ((rowRank_flat ..).mp heq)
end

end
end
section
open Polynomial Module
section
set_option maxHeartbeats 1500000
abbrev Poly(F:Type*) [Field F]:=Polynomial.degreeLE F (132300:ℕ)
abbrev Aug(F:Type*) [Field F]:=Poly F×F
abbrev Rows(F:Type*) [Field F]:=Module.Dual F (Aug F)

private def polyEquiv(F:Type*)[Field F]:Poly F ≃ₗ[F] (Fin 132301→F):=by
 unfold Poly
 rw[←Polynomial.degreeLT_succ_eq_degreeLE]
 exact Polynomial.degreeLTEquiv F 132301

instance finitePoly (F:Type*) [Field F]:FiniteDimensional F (Poly F):=
 Module.Finite.of_injective (polyEquiv F).toLinearMap (polyEquiv F).injective

theorem poly_dim(F:Type*)[Field F]:Module.finrank F (Poly F)=132301:=by
 rw[(polyEquiv F).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem rows_dim(F:Type*)[Field F]:Module.finrank F (Rows F)=132302:=by
 unfold Rows Aug
 rw[Subspace.dual_finrank_eq,Module.finrank_prod,poly_dim,Module.finrank_self]

end
section
open scoped Classical
variable{F E:Type*} [Field F][Field E]
set_option maxHeartbeats 1800000
private theorem euler_coeff(P:F[X])(n:ℕ):
  («X»*P.derivative).coeff n=P.coeff n*(n:F):=by
 cases n with
 | zero=>simp
 | succ n=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
private theorem euler_degree(P:F[X]):
  («X»*P.derivative).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n h
 rw[euler_coeff,coeff_eq_zero_of_natDegree_lt h,zero_mul]
private theorem same_degree{p:ℕ} [CharP F p]{P Q:F[X]}
  (hp:P≠0)(hq:Q≠0)(pd:P.natDegree<p)(qd:Q.natDegree<p)
  (wr:P.derivative*Q=P*Q.derivative):
  P.natDegree=Q.natDegree:=by
 have eq:«X»*P.derivative*Q=P*(«X»*Q.derivative):=by
  rw[mul_assoc,wr,mul_left_comm]
 have h:=congrArg (fun R:F[X]=>R.coeff (P.natDegree+Q.natDegree)) eq
 rw[coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
  coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q),euler_coeff,euler_coeff,
  coeff_natDegree,coeff_natDegree] at h
 apply CharP.natCast_injOn_Iio F p pd qd
 apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
 apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
 rw[h,mul_assoc,mul_comm (Q.natDegree:F)]
private theorem scalar_of_wedge{p:ℕ} [CharP F p]{P Q:F[X]}
  (hp:P≠0)(pd:P.natDegree<p)(qd:Q.natDegree<p)
  (wr:P.derivative*Q=P*Q.derivative):∃c:F,c•P=Q:=by
 by_cases hq:Q=0
 · exact⟨0,by rw[zero_smul,hq]⟩
 have eq:=same_degree hp hq pd qd wr
 let R:=C P.leadingCoeff*Q-C Q.leadingCoeff*P
 have rd:R.natDegree≤P.natDegree:=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
   (natDegree_C_mul_le _ _))
 have zero:R=0:=by
  by_contra hr
  have w:P.derivative*R=P*R.derivative:=by
   simp only[R,derivative_sub,derivative_C_mul]
   linear_combination C P.leadingCoeff*wr
  have de:=same_degree hp hr pd (lt_of_le_of_lt rd pd) w
  have vanish:R.coeff P.natDegree=0:=by
   unfold R
   rw[coeff_sub,coeff_C_mul,coeff_C_mul,coeff_natDegree,eq,coeff_natDegree,
    mul_comm,sub_self]
  rw[de,coeff_natDegree] at vanish
  exact leadingCoeff_ne_zero.mpr hr vanish
 have hh:P.leadingCoeff•Q=Q.leadingCoeff•P:=by
  rw[smul_eq_C_mul,smul_eq_C_mul]
  exact sub_eq_zero.mp zero
 refine⟨P.leadingCoeff⁻¹*Q.leadingCoeff,?_⟩
 rw[mul_smul,←hh,inv_smul_smul₀ (leadingCoeff_ne_zero.mpr hp)]

private def wedge(p:F[X]):F[X] →ₗ[F] F[X] where
 toFun q:=p.derivative*q-p*q.derivative
 map_add' q r:=by simp only[map_add,mul_add];abel
 map_smul' c q:=by simp only[RingHom.id_apply,map_smul,mul_smul_comm,smul_sub]

private lemma wedge_degree{p q:F[X]}
  (hp:p.natDegree≤132300)(hq:q.natDegree≤132300):
  (wedge p q).natDegree<2130706433:=by
 change (p.derivative*q-p*q.derivative).natDegree<_
 refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
 · exact lt_of_le_of_lt (natDegree_mul_le ..) (by have:=natDegree_derivative_le p;omega)
 exact lt_of_le_of_lt (natDegree_mul_le ..) (by have:=natDegree_derivative_le q;omega)

private lemma hasse_two(p:F[X]):
  p.derivative.derivative=hasseDeriv 2 p+hasseDeriv 2 p:=by
 have h:=congrFun (factorial_smul_hasseDeriv (R:=F) 2) p
 simpa only[show Nat.factorial 2=2 by decide,LinearMap.smul_apply,two_smul,LinearMap.add_apply,
  Function.iterate_succ_apply,Function.iterate_zero_apply] using h.symm

variable[Algebra F E]{a b c:E}
private lemma wedge_ode(φ:F[X] →ₐ[F] E){p q:F[X]}
  (hp:a*φ (hasseDeriv 2 p)+b*φ p.derivative+c*φ p=0)
  (hq:a*φ (hasseDeriv 2 q)+b*φ q.derivative+c*φ q=0):
  a*φ ((wedge p q).derivative)+(2*b)*φ (wedge p q)=0:=by
 change a*φ ((p.derivative*q-p*q.derivative).derivative) +
  (2*b)*φ (p.derivative*q-p*q.derivative)=0
 rw[derivative_sub,derivative_mul,derivative_mul,hasse_two,hasse_two]
 simp only[map_add,map_mul,map_sub]
 linear_combination 2*φ q*hp-2*φ p*hq

/-- Wedging with a nonzero solution leaves a first-order equation. -/
theorem ode_dim{V:Type*} [AddCommGroup V][Module F V][FiniteDimensional F V]
  [CharP F 2130706433]
  (φ:F[X] →ₐ[F] E)(hi:Function.Injective φ)(ha:a≠0)
  (f:V →ₗ[F] F[X])(hf:Function.Injective f)
  (hd:∀u,(f u).natDegree≤132300)
  (hs:∀u,a*φ (hasseDeriv 2 (f u))+b*φ ((f u).derivative)+c*φ (f u)=0):
  finrank F V≤2:=by
 by_cases hu:∀u,f u=0
 · have he:finrank F V≤1:=finrank_le_one (0:V) fun v=>
    ⟨0,hf ((hu _).trans (hu v).symm)⟩
   omega
 push Not at hu
 obtain⟨u,hu⟩:=hu
 let L:=(wedge (f u)).comp f
 have hk:finrank F (LinearMap.ker L)≤1:=by
  have hu':u∈LinearMap.ker L:=by
   change (f u).derivative*f u-f u*(f u).derivative=0
   rw[mul_comm,sub_self]
  apply finrank_le_one (R:=F) (⟨u,hu'⟩:LinearMap.ker L)
  intro v
  have hw:(f u).derivative*f v.val-f u*(f v.val).derivative=0:=v.property
  obtain⟨t,ht⟩:=scalar_of_wedge (p:=2130706433) hu ((hd u).trans_lt Dp)
   ((hd v.val).trans_lt Dp) (sub_eq_zero.mp hw)
  exact⟨t,Subtype.ext (hf ((map_smul f t u).trans ht))⟩
 have hr:finrank F (LinearMap.range L)≤1:=by
  have key (w:LinearMap.range L):w.val.natDegree<2130706433 ∧
    a*φ w.val.derivative+(2*b)*φ w.val=0:=by
   obtain⟨q,hq⟩:=w.property
   rw[←hq]
   exact⟨wedge_degree (hd u) (hd q),wedge_ode φ (hs u) (hs q)⟩
  by_cases h:∀w:LinearMap.range L,w.val=0
  · exact finrank_le_one (0:LinearMap.range L) fun v=>
     ⟨0,Subtype.ext ((h _).trans (h v).symm)⟩
  push Not at h
  obtain⟨p,hp⟩:=h
  apply finrank_le_one (R:=F) p
  intro q
  obtain⟨dp,ep⟩:=key p
  obtain⟨dq,eq⟩:=key q
  have hw:p.val.derivative*q.val=p.val*q.val.derivative:=by
   apply hi
   rw[map_mul,map_mul]
   apply mul_left_cancel₀ ha
   linear_combination φ q.val*ep-φ p.val*eq
  obtain⟨t,ht⟩:=scalar_of_wedge hp dp dq hw
  exact⟨t,Subtype.ext ht⟩
 have:=L.finrank_range_add_finrank_ker
 omega
end
end
section
open Polynomial Module Finset
open scoped Classical
variable{F E α:Type*} [Field F][Field E][Algebra F E]
set_option maxHeartbeats 1800000
/-- A specialization of the parameter gives a linear functional over the
extension with a last coordinate for the inhomogeneous term. -/
def odeAt(φ:F[X] →ₐ[F] E)(a b c d:E):Aug F →ₗ[F] E where
 toFun t:=a*φ (hasseDeriv 2 t.1.val)+b*φ t.1.val.derivative +
  c*φ t.1.val+d*algebraMap F E t.2
 map_add' p q:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,mul_add]
  abel
 map_smul' x t:=by
  change a*φ (hasseDeriv 2 (x•t.1.val))+b*φ (derivative (x•t.1.val)) +
   c*φ (x•t.1.val)+d*algebraMap F E (x*t.2) =
   x•(a*φ (hasseDeriv 2 t.1.val)+b*φ t.1.val.derivative +
   c*φ t.1.val+d*algebraMap F E t.2)
  simp only[map_smul,map_mul]
  simp only[Algebra.smul_def]
  ring

private theorem kernel_bound[CharP F 2130706433](φ:F[X] →ₐ[F] E)
  (hi:Function.Injective φ){a b c:E}(ha:a≠0)
  (T:Poly F →ₗ[F] E)
  (hT:∀u:Poly F,T u=0 →
   a*φ (hasseDeriv 2 u.val)+b*φ u.val.derivative+c*φ u.val=0):
  finrank F (LinearMap.ker T)≤2:=by
 let f:LinearMap.ker T →ₗ[F] F[X]:=(Poly F).subtype.comp (LinearMap.ker T).subtype
 have hf:Function.Injective f:=
  (Poly F).injective_subtype.comp (LinearMap.ker T).injective_subtype
 have eq (u:LinearMap.ker T):f u=u.val.val:=rfl
 have hd (u:LinearMap.ker T):(f u).natDegree≤132300:=by
  rw[eq]
  exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp u.val.property)
 have hs (u:LinearMap.ker T):
   a*φ (hasseDeriv 2 (f u))+b*φ (f u).derivative+c*φ (f u)=0:=by
  rw[eq]
  exact hT u.val u.property
 letI:FiniteDimensional F (LinearMap.ker T):=
  FiniteDimensional.finiteDimensional_submodule (LinearMap.ker T)
 exact ode_dim (V:=LinearMap.ker T) (b:=b) (c:=c) φ hi ha f hf hd hs

private theorem rank_of_kernel(L:Aug F →ₗ[F] E)
  (hk:finrank F (LinearMap.ker (L.comp (LinearMap.inl F (Poly F) F)))≤2):
  finrank F (Rows F)≤finrank F (Submodule.span F (Set.range L.dualMap))+3:=by
 let T:=L.comp (LinearMap.inl F (Poly F) F)
 have hm:LinearMap.range T≤LinearMap.range L:=
  LinearMap.range_comp_le_range (LinearMap.inl F (Poly F) F) L
 have hr:=Submodule.finrank_mono hm
 have h:=Nat.add_le_add hr hk
 rw[T.finrank_range_add_finrank_ker,poly_dim] at h
 rw[rows_dim, ←LinearMap.coe_range,Submodule.span_eq,
  LinearMap.finrank_range_dualMap_eq_finrank_range]
 exact Nat.succ_le_succ h

/-- The rows coming from all base-field coordinates of this equation have
codimension at most three. -/
theorem odeAt_rank[CharP F 2130706433](φ:F[X] →ₐ[F] E)
  (hi:Function.Injective φ){a b c d:E}(ha:a≠0):
  finrank F (Rows F) ≤
   finrank F (Submodule.span F (Set.range (odeAt φ a b c d).dualMap))+3:=by
 apply rank_of_kernel
 apply kernel_bound φ hi ha (b:=b) (c:=c)
 intro u h
 change a*φ (hasseDeriv 2 u.val)+b*φ u.val.derivative+c*φ u.val +
  d*algebraMap F E 0=0 at h
 simpa only[map_zero,mul_zero,add_zero] using h

def odeRows(φ:F[X] →ₐ[F] E)(A B C D:E[X])(pt:α→F)(z:α)
  (w:Dual F E):Rows F:=
 (odeAt φ (A.eval (algebraMap F E (pt z))) (B.eval (algebraMap F E (pt z)))
  (C.eval (algebraMap F E (pt z))) (D.eval (algebraMap F E (pt z)))).dualMap w

/-- Apply an arbitrary linear functional to the coefficients before
evaluating at a base-field parameter. -/
private lemma scalar_entry{e:ℕ}(w:Dual F E)(u:E)
  (P:E[X])(hp:P.natDegree≤e):
  ∃Q:F[X],Q.natDegree≤e∧ ∀x:F,w (P.eval (algebraMap F E x)*u)=Q.eval x:=by
 let Q:= ∑i∈range (e+1),C (w (P.coeff i*u))*«X»^i
 refine⟨Q, ?_, ?_⟩
 · apply natDegree_sum_le_of_forall_le
   intro i hi
   exact(natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
 intro x
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_mul,map_sum]
 unfold Q
 rw[eval_finsetSum]
 apply sum_congr rfl
 intro i _
 rw[eval_mul,eval_C,eval_pow,eval_X, ←map_pow,mul_comm (P.coeff i),
  mul_assoc, ←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem odeRows_poly(φ:F[X] →ₐ[F] E)(A B C D:E[X])(pt:α→F){e:ℕ}
  (ha:A.natDegree≤e)(hb:B.natDegree≤e)(hc:C.natDegree≤e)
  (hd:D.natDegree≤e)(ℓ:Rows F →ₗ[F] F)(w:Dual F E):
  ∃P:Polynomial F,P.natDegree≤e∧ ∀z,ℓ (odeRows φ A B C D pt z w)=P.eval (pt z):=by
 let t:=(Module.evalEquiv F (Aug F)).symm ℓ
 obtain⟨P,hp,ap⟩:=scalar_entry w (φ (hasseDeriv 2 t.1.val)) A ha
 obtain⟨Q,hq,aq⟩:=scalar_entry w (φ t.1.val.derivative) B hb
 obtain⟨R,hr,ar⟩:=scalar_entry w (φ t.1.val) C hc
 obtain⟨S,hs,as'⟩:=scalar_entry w (algebraMap F E t.2) D hd
 refine⟨P+Q+R+S, ?_, ?_⟩
 · exact(natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le ((natDegree_add_le ..).trans (max_le hp hq)) hr)) hs)
 intro z
 rw[←Module.apply_evalEquiv_symm_apply F (Aug F) (odeRows φ A B C D pt z w) ℓ]
 change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 t.1.val) +
   B.eval (algebraMap F E (pt z))*φ t.1.val.derivative +
   C.eval (algebraMap F E (pt z))*φ t.1.val +
   D.eval (algebraMap F E (pt z))*algebraMap F E t.2)=_
 simp only[map_add,eval_add,ap,aq,ar,as']

end
section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
section Minor

private theorem coordinateFamily{F V T:Type*} [Field F][AddCommGroup V][Module F V]
  [DecidableEq T]{v:T→V}(h:LinearIndependent F v):
  ∃a:T→V →ₗ[F] F, ∀i j,a i (v j)=if i=j then 1 else 0:=by
 let b:=Module.Basis.span h
 choose a ha using fun i=>(b.coord i).exists_extend
 refine⟨a,fun i j=> ?_⟩
 have hx:=DFunLike.congr_fun (ha i) (b j)
 simpa[b,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm] using hx

/-- A polynomial family of vectors, independent at one point, can lose
independence at no more points than the sum of its individual degrees. -/
private theorem dependent_count{F α V T:Type*} [Field F][AddCommGroup V][Module F V]
  [Fintype T]{A:α→T→V}{pt:α→F}{U:Finset α}{z:α}(hz:z∈U)
  (hpt:Set.InjOn pt (U:Set α))(h:LinearIndependent F (A z))(b:T→ℕ)
  (hpol:∀ℓ:V →ₗ[F] F, ∀j, ∃p:Polynomial F,
   p.natDegree≤b j∧ ∀x∈U,ℓ (A x j)=p.eval (pt x))
  {B:Finset α}(hb:B⊆U)(hdep:∀x∈B, ¬ LinearIndependent F (A x)):
  B.card≤ ∑j,b j:=by
 classical
 obtain⟨a,ha⟩:=coordinateFamily h
 choose p hd hp using fun i j=>hpol (a i) j
 let M:Matrix T T (Polynomial F):=Matrix.of p
 have hbound:M.det.natDegree≤ ∑j,b j:=by
  rw[Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _=> ?_
  have hprod:(∏i,M (σ i) i).natDegree≤ ∑j,b j:=
   (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _=>hd (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
   simpa[hs,Units.smul_def] using hprod
 have heval (x:α) (hx:x∈U):
   M.det.eval (pt x)=(Matrix.of fun i j=>a i (A x j)).det:=by
  change Polynomial.evalRingHom (pt x) M.det=_
  rw[RingHom.map_det]
  congr 1
  ext i j
  exact(hp i j x hx).symm
 have hz':M.det.eval (pt z)=1:=by
  rw[heval z hz]
  have hm:(Matrix.of fun i j=>a i (A z j))=1:=by
   ext i j
   rw[Matrix.one_apply]
   exact ha i j
  rw[hm,Matrix.det_one]
 have hzero (x:α) (hx:x∈B):M.det.eval (pt x)=0:=by
  rw[heval x (hb hx)]
  by_contra hn
  apply hdep x hx
  apply LinearIndependent.of_comp (LinearMap.pi a)
  exact(Matrix.nonsingular_iff_det_ne_zero.mpr hn).linearIndependent_col
 apply le_trans _ hbound
 by_contra! hlt
 have hh:Function.Injective (fun i:B=>pt i):=
  fun i j hij=>Subtype.ext (hpt (hb i.2) (hb j.2) hij)
 have hz0:=Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero M.det hh
  (fun i=>hzero i i.2) (by simpa using hlt)
 simp[hz0] at hz'

/-- Retaining all constant hit rows in the chosen basis saves one column
of degree at most e per hit. -/
theorem rowRank_minor(F:Type*)[Field F]{V α κ ι:Type*} [AddCommGroup V]
  [Module F V][FiniteDimensional F V](original:α→κ→V)(hitRow:ι→V)
  (pt:α→F)(U:Finset α)(e:ℕ)(hpt:Set.InjOn pt (U:Set α))
  (hpol:∀ℓ:V →ₗ[F] F, ∀w, ∃p:Polynomial F,
   p.natDegree≤e∧ ∀x∈U,ℓ (original x w)=p.eval (pt x))
  (S:Finset ι)(hli:LinearIndependent F (fun i:S=>hitRow i))
  (z:α)(hz:z∈U)(B:Finset α)(hb:B⊆U)
  (hdrop:∀x∈B,rowRank F original hitRow S x<rowRank F original hitRow S z):
  B.card≤(Module.finrank F V-S.card)*e:=by
 classical
 let C:=hitRow '' (S:Set ι)
 let W (x:α):=Set.range (original x) ∪ C
 have hC:LinearIndepOn F id C:=
  (show LinearIndepOn F hitRow (S:Set ι) from hli).id_image
 have hs:C⊆W z:=Set.subset_union_right
 let R:=hC.extend hs
 have hr:LinearIndependent F ((↑):R→V):=hC.linearIndepOn_extend hs
 letI:Finite R:=hr.finite
 letI:Fintype R:=Fintype.ofFinite R
 have hrank:rowRank F original hitRow S z=Fintype.card R:=by
  change Module.finrank F (Submodule.span F (W z))=_
  rw[←hC.span_extend_eq_span hs,←finrank_span_eq_card hr,Subtype.range_coe]
 let b (i:R):=if i.1∉C then e else 0
 have hchoose (i:R):∃f:α→V,f z=i.1∧(∀x,f x∈W x) ∧
   ∀ℓ:V →ₗ[F] F, ∃p:Polynomial F,p.natDegree≤b i ∧
    ∀x∈U,ℓ (f x)=p.eval (pt x):=by
  by_cases hi:i.1∈C
  · exact⟨fun _=>i.1,rfl,fun _=>Or.inr hi,fun ℓ=>
     ⟨Polynomial.C (ℓ i.1),by simp,by simp⟩⟩
  obtain⟨w,hw⟩:=(hC.extend_subset hs i.2).resolve_right hi
  refine⟨fun x=>original x w,hw,fun x=>Or.inl (Set.mem_range_self w),?_⟩
  intro ℓ
  simpa[b,hi] using hpol ℓ w
 choose f hf hw hp using hchoose
 let A (x:α) (i:R):=f i x
 have hi:LinearIndependent F (A z):=by
  rw[show A z=((↑):R→V) from funext hf]
  exact hr
 have hdep (x:α) (hx:x∈B):¬ LinearIndependent F (A x):=by
  intro h
  have hle:Set.range (A x)⊆W x:=Set.range_subset_iff.mpr (fun i=>hw i x)
  have hh:=Submodule.finrank_mono (Submodule.span_mono (R:=F) hle)
  rw[finrank_span_eq_card h] at hh
  exact(hdrop x hx).not_ge (hrank.le.trans hh)
 refine(dependent_count hz hpt hi b (fun ℓ i=>hp i ℓ) hb hdep).trans ?_
 let fixed:Finset R:=univ.filter fun i=>i.1∈C
 let ιmap:S→R:=fun i=>⟨hitRow i,hC.subset_extend hs ⟨i,i.2,rfl⟩⟩
 have hinj:Function.Injective ιmap:=
  fun _ _ h=>hli.injective (congrArg Subtype.val h)
 have hm:univ.image ιmap⊆fixed:=by
  intro j hj
  obtain⟨i,_,rfl⟩:=mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,i,i.2,rfl⟩
 have hst:S.card≤fixed.card:=by
  simpa[card_image_of_injective _ hinj] using card_le_card hm
 have hct:fixed.card+(univ.filter fun i:R=>i.1∉C).card=Fintype.card R:=by
  rw[←card_univ]
  exact card_filter_add_card_filter_not _
 have htt:=hct.trans_le hr.fintype_card_le_finrank
 change (∑i:R,if i.1∉C then e else 0)≤_
 rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
 apply Nat.mul_le_mul_right
 apply Nat.le_sub_of_add_le
 rw[add_comm]
 exact(Nat.add_le_add_right hst _).trans htt

end Minor

end
section
open Finset Polynomial
open scoped Classical
section
variable{F α ι:Type*} [Field F]{U:Finset α}{I:Finset ι}{hit:α→ι→ Prop}
/-- Two distinct labels can share no more hits than the degree of their difference. -/
theorem unique_hits(p:α→ Polynomial F)(pin msg:ι→F)
  (hdeg:∀z∈U,(p z).natDegree≤132300)
  (hdist:Set.InjOn p ↑U)(hpin:Set.InjOn pin ↑I)
  (hpt:∀z∈U, ∀i∈I,hit z i→(p z).eval (pin i)=msg i):
  ∀S⊆I, ∀G⊆U,(∀z∈G, ∀i∈S,hit z i)→1<G.card→ S.card≤132300:=by
 intro S hS G hG hh hcard
 obtain⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp hcard
 have hx':=hG hx
 have hy':=hG hy
 have hn:p x-p y≠0:=sub_ne_zero.mpr (fun he=>hxy (hdist hx' hy' he))
 have hi:Set.InjOn pin ↑S:=fun _ ha _ hb=>hpin (hS ha) (hS hb)
 rw[←Finset.card_image_of_injOn hi]
 apply le_trans _ ((natDegree_sub_le (p x) (p y)).trans (max_le (hdeg x hx') (hdeg y hy')))
 apply Polynomial.card_le_degree_of_subset_roots
 intro z hz
 obtain⟨i,hnode,rfl⟩:=Finset.mem_image.mp hz
 rw[mem_roots hn,IsRoot.def,eval_sub,hpt x hx' i (hS hnode) (hh x hx i hnode),
  hpt y hy' i (hS hnode) (hh y hy i hnode),sub_self]

/-- A fixed hit equation, with the last coordinate homogenizing the target. -/
def hitRow(pin msg:ι→F)(i:ι):
  Module.Dual F (Polynomial.degreeLE F 132300×F) where
 toFun w:=(w.1.val).eval (pin i)-w.2*msg i
 map_add' w v:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,eval_add,add_mul]
  ring
 map_smul' c w:=by
  simp[eval_smul,mul_sub,mul_assoc]

@[simp] theorem hitRow_apply (pin msg:ι→F) (i:ι)
  (w:Polynomial.degreeLE F 132300×F):
  hitRow pin msg i w=w.1.val.eval (pin i)-w.2*msg i:=rfl

/-- Lagrange interpolants with last coordinate zero separate the hit rows. -/
theorem hitRow_independent(pin msg:ι→F)(S:Finset ι)
  (hpin:Set.InjOn pin ↑S)(hs:S.card≤132301):
  LinearIndependent F (fun i:S=>hitRow pin msg i):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 let q:Polynomial.degreeLE F 132300:=⟨Lagrange.basis S pin i,
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
   (show(Lagrange.basis S pin i).natDegree≤132300 by
    rw[Lagrange.natDegree_basis hpin i.property]
    omega))⟩
 have h:=DFunLike.congr_fun hc (q,0)
 simp only[LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,
  hitRow_apply,smul_eq_mul,zero_mul,sub_zero] at h
 rw[Finset.sum_eq_single i] at h
 · simpa only[q,Lagrange.eval_basis_self hpin i.property,mul_one] using h
 · intro j _ hji
   have hij:i.val≠j.val:=fun e=>hji (Subtype.ext e.symm)
   simp only[q,Lagrange.eval_basis_of_ne hij j.property,mul_zero]
 · simp

end
section
variable{F α κ ι:Type*} [Field F]{U:Finset α}{I:Finset ι}{e:ℕ}
set_option maxHeartbeats 1800000
/-- Evaluate an augmented row at the solution with last coordinate one. -/
def solutionTest(p:α→ Poly F)(z:α):Rows F →ₗ[F] F where
 toFun r:=r (p z,1)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl

theorem solutionTest_ne(p:α→ Poly F)(z:α):solutionTest p z≠0:=by
 intro h
 have ha:=DFunLike.congr_fun h (LinearMap.snd F (Poly F) F)
 exact one_ne_zero (show(1:F)=0 from ha)

theorem polynomial_rule
  (original:α→κ→Rows F)(p:α→ Poly F)(pt:α→F)(pin msg:ι→F)
  (hpt:Set.InjOn pt ↑U)(hpin:Set.InjOn pin ↑I)
  (hdist:Set.InjOn (fun z=>(p z).val) ↑U)
  (hpol:∀ℓ:Rows F →ₗ[F] F, ∀w, ∃P:Polynomial F,P.natDegree≤e ∧
   ∀z∈U,ℓ (original z w)=P.eval (pt z))
  (horig:∀z∈U, ∀w,original z w (p z,1)=0):
  Rule (fun z i=>(p z).val.eval (pin i)=msg i) I e (Module.finrank F (Rows F))
   (rowRank F original (hitRow pin msg)) U:=by
 apply row_rule original (hitRow pin msg) (solutionTest p) (fun z _=>solutionTest_ne p z) horig
 · intro z _ i _
   change ((p z).val.eval (pin i)=msg i)↔hitRow pin msg i (p z,1)=0
   rw[hitRow_apply,one_mul,sub_eq_zero]
 · have hdeg (z:α) (_:z∈U):(p z).val.natDegree≤132300:=
    natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
   exact unique_hits (fun z=>(p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h=>h)
 · intro S hs hn z hz B hb hdrop
   have hi:Set.InjOn pin ↑S:=fun _ ha _ hb=>hpin (hs ha) (hs hb)
   have h:=rowRank_minor F original (hitRow pin msg) pt U e hpt hpol S
    (hitRow_independent pin msg S hi hn) z hz B hb hdrop
   rw[rows_dim] at h
   exact h

end
section
variable{F E α ι:Type*} [Field F][Field E][Algebra F E]
 [CharP F 2130706433]{I:Finset ι}{U:Finset α}{e:ℕ}
set_option maxHeartbeats 1800000
theorem ode_card(φ:F[X] →ₐ[F] E)(hφ:Function.Injective φ)
  (A B C D:E[X])(f:α→F[X])(pt:α→F)(pin msg:ι→F)
  (hn:I.card=262144)(hpt:Set.InjOn pt ↑U)(hpin:Set.InjOn pin ↑I)
  (hdist:Set.InjOn f ↑U)(hd:∀z∈U,(f z).natDegree≤132300)
  (he:0<e)(ha:A.natDegree≤e)(hb:B.natDegree≤e)
  (hc:C.natDegree≤e)(hd':D.natDegree≤e)
  (hA:∀z∈U,A.eval (algebraMap F E (pt z))≠0)
  (hode:∀z∈U,
   A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (f z)) +
   B.eval (algebraMap F E (pt z))*φ ((f z).derivative) +
   C.eval (algebraMap F E (pt z))*φ (f z)+D.eval (algebraMap F E (pt z))=0)
  (hm:∀z∈U,178305≤(I.filter fun i=>(f z).eval (pin i)=msg i).card):
  U.card≤432302*e:=by
 let p:α→ Poly F:=fun z=>
  if hz:z∈U then
   ⟨f z,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd z hz))⟩ else 0
 have hp (z:α) (hz:z∈U):(p z).val=f z:=by simp only[p,dif_pos hz]
 have hinj:Set.InjOn (fun z=>(p z).val) ↑U:=by
  intro x hx y hy h
  exact hdist hx hy ((hp x hx).symm.trans (h.trans (hp y hy)))
 have hpol (ℓ:Rows F →ₗ[F] F) (w:Module.Dual F E):
   ∃P:F[X],P.natDegree≤e∧ ∀z∈U,
    ℓ (odeRows φ A B C D pt z w)=P.eval (pt z):=by
  obtain⟨P,hP,hp'⟩:=odeRows_poly φ A B C D pt ha hb hc hd' ℓ w
  exact⟨P,hP,fun z _=>hp' z⟩
 have horig (z:α) (hz:z∈U) (w:Module.Dual F E):
   odeRows φ A B C D pt z w (p z,1)=0:=by
  change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (p z).val) +
   B.eval (algebraMap F E (pt z))*φ (p z).val.derivative +
   C.eval (algebraMap F E (pt z))*φ (p z).val +
   D.eval (algebraMap F E (pt z))*algebraMap F E 1)=0
  rw[map_one,mul_one,hp z hz,hode z hz,map_zero]
 have h:=polynomial_rule (odeRows φ A B C D pt) p pt pin msg hpt hpin hinj hpol horig
 apply h.card hn he
 · intro z hz
   simpa only[hp z hz] using hm z hz
 intro z hz
 rw[rowRank_empty]
 exact odeAt_rank φ hφ (b:=B.eval (algebraMap F E (pt z)))
  (c:=C.eval (algebraMap F E (pt z))) (d:=D.eval (algebraMap F E (pt z))) (hA z hz)
end
end
end Koala29.Cramer
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Iris71.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
namespace Edge72
open Iris71.Census (scale p p_pos scale_pos)
variable{d r x y:ℚ}{f:Tax}{i:ℕ}{q:Tariff}{C:Dual.Sheet}
def touch:ℕ→ℚ
 | 1=>13/33
 | 2=>18/43
 | 3=>77/177
 | 4=>4/9
 | 5=>83/183
 | 6=>17/37
 | 7=>22/47
 | 8=>91/191
 | 9=>47/97
 | _=>97/197

def Checks(f:Tax):=
 f.L≤55775∧1670000000≤f.loss∧f.A 0≤5221135959472 ∧
 ∀j:Fin 10,let i:=j.val+1;let v:=touch i
        val (f.A i)*val 101000000*p≤(2*v-2*v^2)/(4001/1000)*scale ∧
        (2*v-v^2)*f.L*val 101000000/274860000/(4001/1000)*scale≤val (f.U i)*val 101000000*p
instance (f:Tax):Decidable (Checks f):=by unfold Checks;infer_instance

theorem tangent(e v:ℚ)(he:0≤e):
  ((2*v-v^2)*e-v^2)/(4001/1000)≤e^2/(4001/1000*(1+e)):=by
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 linarith only[sq_nonneg (e-v*(1+e))]

theorem support(hd:0<d)(h:Checks f)(hi:1≤ i)(hj:i≤10):
  min (val (f.A 0)-val (f.U 0)*d) (val (f.A i)-val (f.U i)*d)*val 101000000*p ≤
   reciprocal (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ scale_pos.le,min_mul_of_nonneg _ _ (val_nn _),
  min_mul_of_nonneg _ _ p_pos.le]
 apply le_min
 · apply min_le_of_left_le
   apply(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (val_nn _) hd.le)).trans (val_le.mpr h.2.2.1)) (val_nn _)) p_pos.le).trans
   norm_num[val,unit,Certificate.rat,p,scale]
 apply min_le_of_right_le
 apply le_trans _ (mul_le_mul_of_nonneg_right (tangent e (touch i) (le_max_left _ _)) scale_pos.le)
 have ht:=h.2.2.2 ⟨i-1,by omega⟩
 dsimp only at ht
 rw[Nat.sub_add_cancel hi] at ht
 have h₀:0≤2*touch i-(touch i)^2:=by
  unfold touch
  split<;>norm_num
 have he:1-f.L*(val 101000000*d)/274860000≤e:=le_max_right _ _
 linarith only[ht.1,mul_le_mul_of_nonneg_right ht.2 hd.le,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h₀) scale_pos.le]

theorem ramp(hd:0<d)(hc:d*r≤val f.C)(hl:f.L≤68998)(hv:f.C≤1960000000):
  (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
   reciprocal (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 have he:0≤e:=le_max_left _ _
 have hh:1-(68998:ℚ)*(101/100*d)/274860000≤e:=by
  apply le_trans _ (le_max_right _ _)
  have hb:(f.L:ℚ)≤68998:=by exact_mod_cast hl
  norm_num[val,unit,Certificate.rat]
  linarith only[mul_le_mul_of_nonneg_right hb hd.le]
 have ht:d*r≤196/10:=hc.trans ((val_le.mpr hv).trans (by norm_num[val,unit,Certificate.rat]))
 have h₁:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ scale_pos.le]
 apply le_min
 · have h₀:=mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
   norm_num[val,unit,Certificate.rat,p,scale]
   linarith only[h₀]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (tangent e (46/100) he) scale_pos.le)
 norm_num[val,unit,Certificate.rat,p,scale]
 linarith only[hh,ht,h₁,hd]

theorem adjusted(hd:0<d)(hc:d*r≤val f.C)(h:Checks f):
  (52152-f.lossAt r*d)*val 101000000*p≤reciprocal (f.L*(val 101000000*d))*scale:=by
 have old:(52152-val f.loss*d)*val 101000000*p≤reciprocal (f.L*(val 101000000*d))*scale:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (reciprocal_tangent
   (mul_nonneg (Nat.cast_nonneg f.L) (mul_nonneg (val_nn 101000000) hd.le))) scale_pos.le)
  have h₁:=mul_le_mul_of_nonneg_right (val_le.mpr h.2.1) hd.le
  have h₂:=mul_le_mul_of_nonneg_right (show(f.L:ℚ)≤55775 by exact_mod_cast h.1) hd.le
  norm_num[val,Certificate.rat,unit,p,scale] at h₁ ⊢
  linarith only[hd,h₁,h₂]
 unfold Tax.lossAt
 split
 · rename_i hcfg
   rcases min_choice (val f.loss) (max 0 (209/10-280*r)) with he|he
   · rw[he];exact old
   rw[he];exact ramp hd hc hcfg.1 hcfg.2
 exact old
open Sheets
variable{e:Entry}{b:Bounds}{E z f' u:ℚ}
theorem cost(hd:0<d)(hr:0<r)(hs:C.Span q.phase (val 101000000*d))
  (ht:(x-y*d)*val 101000000*p≤reciprocal (q.tax.L*(val 101000000*d))*scale)
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤Lines.B*f'):
  max 0 (axisCost x (val b.z) b.tick r d-y*r)*z≤r*(Card.mass C):=by
 have hc:(x/d-y)*C.N≤C.H:=by
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  change reciprocal (q.tax.L*(val 101000000*d))*C.N*scale≤val 101000000*d*p*C.H at hs
  field_simp
  linarith only[hs,mul_le_mul_of_nonneg_right ht C.samples]
 have hm:(x/d-y)*z≤C.H:=by
  rcases le_total 0 (x/d-y) with ha|ha
  · exact(mul_le_mul_of_nonneg_left hz ha).trans hc
  exact(mul_nonpos_of_nonpos_of_nonneg ha hz').trans C.height
 rw[max_mul_of_nonneg _ _ hz',zero_mul]
 apply max_le (mul_nonneg hr.le (mass_nn C))
 unfold axisCost Card.mass
 rw[←div_mul_eq_mul_div]
 have h₁:=mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-b.tick))
 have h₂:=mul_le_mul_of_nonneg_left hn Sheets.B_pos.le
 linarith only[mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left h₁ hr.le,
  mul_le_mul_of_nonneg_left h₂ hr.le]

theorem lowerCost(hd:0<d)(hc:d*r≤val q.tax.C)(hs:C.Span q.phase (val 101000000*d))
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤Lines.B*f')(hf:Sheets.Frame q.phase E)(ha:OpenAt e r)
  (h:Checks q.tax)(hi:1≤ i)(hj:i≤10)(hu:u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 apply(mul_le_mul_of_nonneg_right hu hz').trans
 unfold Tariff.lower
 rw[mul_assoc]
 have h₁:val q.tax.axis*(r*Card.mass C)≤Card.q C E e.t:=by
  apply(le_div_iff₀ (Sheets.norm_pos hf.positive)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right ha.2.2 (mass_nn C))
  have hf':val q.tax.axis*Sheets.norm E≤1:=hf.axis
  linarith only[mul_le_mul_of_nonneg_right hf' (mul_nonneg ha.2.1.le (mass_nn C))]
 apply le_trans _ h₁
 apply mul_le_mul_of_nonneg_left _ (val_nn _)
 rw[max_mul_of_nonneg _ _ hz',min_mul_of_nonneg _ _ hz']
 refine max_le ?_ (cost hd ha.2.1 hs (adjusted hd hc h) hn hz hz' hx)
 have hs':=support hd h hi hj
 rcases min_choice (val (q.tax.A 0)-val (q.tax.U 0)*d) (val (q.tax.A i)-val (q.tax.U i)*d) with h₀|h₀
 · rw[h₀] at hs'
   exact min_le_of_left_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
 rw[h₀] at hs'
 exact min_le_of_right_le (cost hd ha.2.1 hs hs' hn hz hz' hx)

open Plane
def narrow(j f:ℚ):=j/f+f/θ+1
variable{j:ℚ}

theorem room(hxy:y≤x)(hy:1≤y)(hj:0≤j)(hf:f'=fee θ x y):
  Room θ x y j (narrow j f'):=by
 have hy':0≤y:=by linarith only[hy]
 have hx:=hy'.trans hxy
 have hp:0<f':=by linarith only[hy,hf,slope.le_fee hxy]
 have h₀:=div_nonneg hj hp.le
 have hu:x≤f'/θ:=by
  apply(le_div_iff₀ θ_pos).mpr
  rw[hf]
  unfold fee θ
  linarith only[hy']
 have hw:y≤θ*(f'/θ):=by
  rw[mul_div_cancel₀ _ θ_pos.ne',hf]
  exact slope.le_fee hxy
 refine⟨by unfold narrow;linarith only[hu,h₀],?_,?_,?_⟩
 · unfold narrow
   linarith only[hw,mul_nonneg θ_pos.le h₀,θ_pos]
 · have h₃:area x y≤f'/θ*f':=by
    apply le_of_mul_le_mul_right _ θ_pos
    rw[mul_right_comm,div_mul_cancel₀ _ θ_pos.ne',hf]
    unfold fee area θ
    linarith only[sq_nonneg (x-y),sq_nonneg y]
   rw[←hf]
   unfold narrow
   linarith only[h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
 · intro _
   have h₄:=hf.le.trans (slope.fee_le hxy)
   unfold narrow
   linarith only[hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right hu hx]

theorem sheet(hs:C.Reads q.phase x y j)(hf:Sheets.Frame q.phase E)
  (hc:Card.Cartesian C q.phase E e.t)(ha:OpenAt e r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f'=fee θ x y)(h₆:f'/θ+1≤b.tick)
  (hz:z≤C.N)(hz':0≤z)(hx:val b.z*z≤Lines.B*f')
  (h:Checks q.tax)(hi:1≤ i)(hi':i≤10)
  (hu:∀d,0<d→d*r≤val q.tax.C→u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 let D:=(E+2)/(e.t-val 215000)
 let d:=min D (narrow j f')
 have hd:0<D:=div_pos (by linarith only[hf.positive]) (Sheets.available ha)
 have hp:0<f':=by linarith only[hy,he,slope.le_fee hxy]
 have hw:=room hxy hy hj he
 have hv:0<narrow j f':=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val q.tax.C:=by
  have h₁:d*r≤D*(e.t-val 215000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ (Sheets.available ha).ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.cart)
 have hn':f'*max 0 (d-b.tick)≤C.n:=by
  have h₂:d≤narrow j f':=min_le_right _ _
  unfold narrow at h₂
  have h₃:d-b.tick≤j/f':=by linarith only[h₆,h₂]
  rw[mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
   ((mul_div_cancel₀ j hp.ne').le.trans hn))
 have hd':0<d:=lt_min hd hv
 refine lowerCost hd' ht ?_ hn' hz hz' hx hf ha h hi hi' (hu d hd' ht)
 rcases min_choice D (narrow j f') with h₁|h₁
 · change d=D at h₁
   rw[h₁]
   exact hc.1
 · change d=narrow j f' at h₁
   rw[h₁]
   exact hs _ hw

end Edge72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:Decoders}{w:K}{t Γ:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}

theorem capCount{I:Finset (Ideal R)}{x:Ideal R→ℚ}{z:ℚ}
  (hz:0≤z)(hn:∀J∈I,0≤x J)(hu:z≤ ∑J∈I,x J):
  z≤ ∑J∈I,min z (x J):=by
 by_cases h:∀J∈I,x J≤z
 · exact hu.trans (sum_le_sum fun J hj=>le_min (h J hj) le_rfl)
 push Not at h
 obtain⟨J,hj,hm⟩:=h
 exact(le_min le_rfl hm.le).trans (single_le_sum (f:=fun J=>min z (x J))
  (fun K hk=>le_min hz (hn K hk)) hj)

theorem Batch.axisPay(u:Batch c g w t E e)(q:Service g w t N C i j E p)
  (he:0≤e.N)
  (hx:∀J∈u.nodes,c.dim J=1→ ∀r,OpenAt e r→ ∀m,1≤ m→m≤10 →
   ∀z,(∀d,0<d→d*r≤val p.sheet.law.tax.C→z≤p.sheet.law.lower a m r d) →
   z*min e.N (c.samples J (u.fibre J))≤c.pay E J):
  p.sheet.law.AxisPaid a e:=by
 intro r hr m hm hm' z hz
 have hl:0≤p.sheet.law.limit r:=by
  unfold Tariff.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.sheet.law.receipt z r:=
  le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
 have ht:=capCount he (fun _ _=>le_max_left ..) (u.count hr.1)
 apply(mul_le_mul_of_nonneg_left ht hp).trans
 apply le_trans _ u.price
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.samples J (u.fibre J):=le_max_left ..
 have hle:=mul_le_mul_of_nonneg_left (min_le_right e.N (c.samples J (u.fibre J))) hp
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply hle.trans
   apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hours J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hours J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
   simpa only[Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
    Lines.adjusted,Lines.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min he hn)).trans
   rw[max_mul_of_nonneg _ _ (le_min he hn)]
   exact max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) (p.sheet.law.phase.cart_nn hr.2.1.le)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj)))
    (hx J hj hd r hr m hm hm' z hz)
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

section
set_option autoImplicit false
section
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:Decoders}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}

theorem Batch.payPlane(u:Batch c g w t E e)(s:Selection N G C E L f (Settlement.lane laneNo) i j)
  (ok:Qualified p E height)(hh:h≤height)(lo:968≤h)(hi:h≤5526)
  (pk:n0aC g w t h)(fit:Fitted p i base E)(hM:5411000≤M)
  (hc:Edge72.Checks p.sheet.law.tax)(he:0≤e.N)
  (through:∀J∈u.nodes,P≤J)(pl:PlaneLaw P F d)(hy:1≤planeY F)
  (hq:Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤Lines.B*Plane.fee θ (planeX F) (planeY F)):
  p.sheet.law.AxisPaid a e:=by
 apply u.axisPay (ok.service lo hi hh pk s fit hM) he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.panel s ok hh lo hi pk fit hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:Surface J:=(hvalid.resolve_left (by simp)).2
 obtain⟨hf,hm₀,h₁,h₂,h₃⟩:=ok
 have hjc:=n2y1 hh
 have hjFrame:=n2y3 hh
 have tune:Tuning72 p.sheet.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 have frame:=Sheets.frame hf
 have ht:i.hi≤8420:=fit.1.symm.trans_le (hm₀.trans Dp)
 have cart:=Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
  (u.subset J hj) (u.onCurve J hj)
 have h₀:=π.reads pl.prime (through J hj pl.mem) pl.free hy
 let B:=surfaceSheet J π.size.le (u.fibre J).card
 have hq':=Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
  (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
 unfold Sheets.Card.q at hq'
 unfold Children.samples Children.loss Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
 rw[←mul_div_assoc]
 exact hq'
end Iris71.Certificate.Corridor.Auction
end
/- AtlasAxisMix71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_zero{A:System}(hp:Parent P true)(ha:Good A):mixed P [T,A,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hs:=seed_other hp.seeds
 have hm:=generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
 rw[hp.size,Fintype.card_fin] at hm
 have hj:dim (P.map (generic slotsT Ω))≤2:=by omega
 have h₁:=ha.change_system (Generic 1) (generic slotsT Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
  mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
   (by simp[hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
theorem axis_cross(hp:Parent P true):
  mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
 mixed_perm ((repeat_pair T_good S_good).cons jet_good) hp.size.le
  ((List.Perm.swap S T []).cons _)
theorem axis_seed_s(hp:Parent P true):
  mixed P [S,stageBox,stageBox]=88024^2*(degreeI P+2*Lines.B*degreeG P):=by
 have hv:=jet_good.mul (T_good.pow 276800)
 rw[other_face,full_seed S_good hv S_good hp.size,
  rotate3 hp.size.le hv S_good S_good,rotate3 hp.size.le S_good S_good hv,
  edge_square hp.prime hp.size (seed_first hp.seeds) hv,
  edge_square hp.prime hp.size (seed_first hp.seeds) S_good,
  rotate3 hp.size.le hv hv S_good,rotate3 hp.size.le hv S_good hv,
  full_seed S_good jet_good T_good hp.size,seeds_right hp.prime hp.size hp.seeds,
  degreeI,degreeG,Lines.B]
 push_cast
 ring
theorem axis_seed_t(hp:Parent P true):
  mixed P [T,stageBox,stageBox]=88024^2*(degreeJ P+2*Lines.A*degreeG P):=by
 have hv:=jet_good.mul (S_good.pow 3120000)
 rw[Iris71.Certificate.Corridor.Section.full_face,full_seed T_good hv T_good hp.size,
  rotate3 hp.size.le hv T_good T_good,rotate3 hp.size.le T_good T_good hv,
  axis_zero hp hv,axis_zero hp T_good,
  rotate3 hp.size.le hv hv T_good,rotate3 hp.size.le hv T_good hv,
  full_seed T_good jet_good S_good hp.size,
  rotate3 hp.size.le S_good T_good S_good,rotate3 hp.size.le T_good S_good S_good,
  seeds_left hp.prime hp.size hp.seeds,axis_cross hp,
  degreeJ,degreeG,Lines.A]
 push_cast
 ring
end Iris71.Geo
end
end

/- AtlasAxisIndex71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_subset : «Y» ≤ stageBox := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
 apply(box_mem slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem axis_double(hp:Parent P true):
  2*88024*degreeG P≤ mixed P [S*T,S*T,stageBox]:=by
 have hd:=hp.size.le
 have hg:=S_good.mul T_good
 have he:=mixed_mono (repeat_pair hg hg) hd jet_good (show Good stageBox from padded_good ..)
  axis_subset
 rw[rotate3 hd jet_good hg hg,rotate3 hd (show Good stageBox from padded_good ..) hg hg] at he
 apply le_trans _ he
 rw[mixed_mul (repeat_pair hg jet_good) hd S_good T_good,rotate3 hd S_good hg jet_good,
  rotate3 hd T_good hg jet_good,mixed_mul (repeat_pair jet_good S_good) hd S_good T_good,
  mixed_mul (repeat_pair jet_good T_good) hd S_good T_good,
  rotate3 hd T_good jet_good S_good,rotate3 hd S_good jet_good T_good,axis_cross hp,degreeG]
 linarith only[mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons S_good) hd,
  mixed_nonneg (I:=P) ((repeat_pair jet_good T_good).cons T_good) hd]
def thirdJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem axis_index(hp:Parent P true)(h:0≤degreeG P):
  thirdJet P*(2*degreeG P) ≤
   (degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P)^2:=by
 have hv:Good stageBox:=padded_good ..
 have he:=prime_index hp.prime hv (S_good.mul T_good) (padded_coords slots Ω Atlas71.Physical.Revised.limits)
  (n:=1) hp.size
 change mixed P [stageBox,stageBox,stageBox]*mixed P [S*T,S*T,stageBox] ≤
  mixed P [S*T,stageBox,stageBox]^2 at he
 rw[mixed_mul (repeat_pair hv hv) hp.size.le S_good T_good,
  axis_seed_s hp,axis_seed_t hp] at he
 have hm:=deg_mono P jet_good hv axis_subset
 rw[deg,deg,hp.size] at hm
 have hl:=mul_le_mul hm (axis_double hp) (by positivity)
  (mixed_nonneg ((repeat_pair hv hv).cons hv) hp.size.le)
 change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [stageBox,stageBox,stageBox] * _ at hl
 unfold thirdJet
 linarith only[he,hl]
end Iris71.Geo
end
end

/- AtlasAxisSeed71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_dependent(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  surfaceN P=0:=by
 let π:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=MvPolynomial.rename (seedSlot slots)
 let W (i:Fin 2):=varied Ω (MvPolynomial.X i:MvPolynomial (Fin 2) Ω)
 have hw (i:Fin 2):Good (W i):=varied_good _
 have ht:(seedIdeal P).IsPrime:=hp.comap _
 have hv:=dim_strict (show(⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
  (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at hv
 have hl:ProperList [W 0,W 1]:=
  ((show ProperList [] from by simp[ProperList]).cons (hw 1)).cons (hw 0)
 have he:=projection_drop hp π _ hl hd.le hv
 have eq (i:Fin 2):carry π (W i)=varied Ω (MvPolynomial.X (seedSlot slots i):R):=by
  unfold carry W varied π
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
   map_one,MvPolynomial.rename_X]
 simp only[List.map_cons,List.map_nil,eq] at he
 rw[surfaceN,S_varied,T_varied]
 exact he
theorem axis_edges(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  edgeCost S P 1=surfaceH P∧edgeCost T P 1=surfaceJ P:=by
 have hs:mixed P [S,S]=0:=by rw[S_varied,square_null hp hd.le]
 have ht:mixed P [T,T]=0:=by rw[T_varied,square_null hp hd.le]
 have hn:mixed P [S,T]=0:=axis_dependent hp hd hi
 have hn':mixed P [T,S]=0:=
  (mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap _ _ _)).trans hn
 simp only[edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ]
 constructor
 · rw[other_face,single_seed S_good (jet_good.mul (T_good.pow _)) S_good hd,
    mixed_plus (proper1 S_good) hd.le jet_good T_good,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
 rw[Iris71.Certificate.Corridor.Section.full_face,single_seed T_good (jet_good.mul (S_good.pow _)) T_good hd,
  mixed_plus (proper1 T_good) hd.le jet_good S_good,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end Iris71.Geo
end
end

/- AtlasAxisArea71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
def secondJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem secondJet_nn(hd:dim P=2):0≤ secondJet P:=
 div_nonneg (mixed_nonneg (repeat_pair jet_good jet_good) hd.le) (by positivity)
theorem axis_area(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  Iris71.Certificate.Corridor.Section.area5 P 2=secondJet P+2*Lines.A*surfaceH P+2*Lines.B*surfaceJ P:=by
 have hw:Good stageBox:=padded_good ..
 have h₁:=(axis_edges hp hd hi).1
 have h₂:=(axis_edges hp hd hi).2
 simp only[edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ] at h₁ h₂
 have he : mixed P [stageBox,stageBox] = mixed P [«Y»,stageBox]+
   3120000*mixed P [S,stageBox]+276800*mixed P [T,stageBox]:=by
  conv_lhs=>arg 2;lhs;rw[Iris71.Certificate.Corridor.Section.full_face]
  rw[mixed_plus (proper1 hw) hd.le (jet_good.mul (S_good.pow _)) T_good,
   mixed_plus (proper1 hw) hd.le jet_good S_good]
  push_cast
  rfl
 have ht : mixed P [«Y»,stageBox] = mixed P [«Y»,«Y»]+3120000*mixed P [«Y»,S]+276800*mixed P [«Y»,T] := by
  rw[Iris71.Certificate.Corridor.Section.full_face,single_seed jet_good (jet_good.mul (S_good.pow _)) T_good hd,
   mixed_plus (proper1 jet_good) hd.le jet_good S_good,
   mixed_perm (repeat_pair S_good jet_good) hd.le (List.Perm.swap _ _ _)]
  push_cast
  rfl
 rw[Iris71.Certificate.Corridor.Section.area5,deg,hd,secondJet,surfaceH,surfaceJ,Lines.A,Lines.B]
 simp only[List.replicate_succ,List.replicate_zero]
 linarith only[he,ht,h₁,h₂]
end Iris71.Geo
end
end

/- AtlasAxisThin71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
def axisBill(u:ℚ)(P:Ideal R):=
 u*Census.p*surfaceH P+surfaceN P+800000*surfaceJ P+38*secondJet P
theorem bill_loss{u:ℚ}(hd:dim P=2)(hu:0≤u):
  surfaceLoss P≤axisBill u P:=by
 have hl:=mul_nonneg (mul_nonneg hu (show 0≤Census.p by norm_num[Census.p])) (surfaceH_nn hd.le)
 rw[surfaceLoss,axisBill]
 linarith only[hl,secondJet_nn hd]
theorem axis_thin{u:ℚ}(hu:7≤u)(hp:P.IsPrime)(hd:dim P=2)
  (hi:seedIdeal P≠ ⊥)(hj:surfaceJ P≤3490000)(hz:On g s P Γ):
  (Γ.card:ℚ)≤axisBill u P:=by
 have h₀:0≤axisBill u P:=
  (surfaceLoss_nn hd.le).trans (bill_loss hd (by linarith only[hu]))
 have e:=axis_edges hp hd hi
 have h₁:=surfaceH_nn hd.le
 have h₂:=surfaceJ_nn hd.le
 have h₃:=secondJet_nn hd
 have h₄:=surfaceN_nn hd.le
 have h₅:=mul_le_mul_of_nonneg_right hu h₁
 unfold axisBill Census.p
 by_cases hn:Nonconstant P 3
 · by_cases ht:pEquation∈P
   · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
     · simp only[Finset.card_empty,Nat.cast_zero];exact h₀
     have hm:P≤ stamp g s v:=fun _ hh=>hz v hv _ hh
     have he:=graph_minimum hp (d:=1) hd hn ht hm
     rw[e.2,pow_one] at he
     norm_num[p7000] at he
     linarith only[he,hj]
   have he:=edge_charge hp (d:=1) hd hi ht hz
   rw[e.1,e.2,pow_one] at he
   norm_num[p7000] at he
   linarith only[he,h₁,h₂,h₃,h₄,h₅]
 have hh:=area5_floor hp hd
 rw[axis_area hp hd hi,Lines.A,Lines.B] at hh
 linarith only[hh,single_s hz hn,h₁,h₂,h₃,h₄,h₅]
end Iris71.Geo
end
end

/- AtlasAxisRead71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{Q N D₀:R}
def AxisRead(P:Ideal R)(F:R)(w:ℚ):Prop:=
 ∀Q N D₀,Flow.Probe P F Q N D₀→Q∉P →
  ∀J:Ideal R,J.IsPrime→dim J=2→ P≤J→Q∈J→seedIdeal J= ⊥ →
   ∃k:Bool,Reading (projected k J) w
theorem axis_read_high(hp:Parent P true)(p:PlaneLaw P F d)(hy:1≤planeY F)
  (hy':2≤planeY F∨4≤planeX F):
  AxisRead P F (degreeG P/Plane.a θ):=by
 intro Q N D₀ r hn J hj hJ hl hm hi
 have hr:=p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi true)
 refine⟨true,plane_reading hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.exactG hp.size).ge)⟩
 exact_mod_cast (show 2≤planeY F∨4≤planeX F by omega)
end Iris71.Geo
end
end

/- AtlasAxisRate71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{w u v a b r:ℚ}
structure AxisRate(w u:ℚ):Prop where
 positive:0<101/100*w
 ceiling:101/100*w≤3252
 seven:7≤u
 pay:101/100*w≤reciprocal (72936*(101/100*w))*u
theorem axis_rate(hv:1≤v)(ha:v≤a)(hb:0<b)(hr:7≤r)
  (h₁:101/100*b*a≤3252)
  (h₂:101/100*b≤reciprocal (72936*(101/100*b*a))*r):
  AxisRate (b*v) (r*v):=by
 have h₀:0<v:=by linarith only[hv]
 have hr':0<r:=by linarith only[hr]
 have hl:=mul_le_mul_of_nonneg_left ha (show(0:ℚ)≤101/100*b by positivity)
 rw[mul_assoc (101/100:ℚ) b v] at hl
 refine⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
 have he:=reciprocal_anti (mul_le_mul_of_nonneg_left hl (by norm_num:(0:ℚ)≤72936))
 rw[←mul_assoc,←mul_assoc _ r]
 rw[←mul_assoc (101/100:ℚ) b v] at he
 exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem axis_rate_tall(hv:1≤v)(ha:v≤185):
  AxisRate (v/Plane.a θ) (40*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]
theorem axis_rate_full(hv:1≤v)(ha:v≤82):
  AxisRate (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]
theorem AxisRate.price(r:AxisRate w u)(hc:c.L≤72936)
  {D:Dual.Sheet}(hd:D.Span c (val 101000000*w)):
  D.N*Census.scale≤u*Census.p*D.H:=by
 rw[Dual.Sheet.Span,show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]] at hd
 have hw:=r.positive
 have hp:=r.pay
 have hL:(c.L:ℚ)≤72936:=by exact_mod_cast hc
 have h₁:=reciprocal_anti (mul_le_mul_of_nonneg_right hL hw.le)
 have hu:0≤u:=by linarith only[r.seven]
 have h₂:=hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
 have h₃:0<reciprocal (↑c.L*(101/100*w)):=by
  by_contra! hh
  exact(not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
 apply le_of_mul_le_mul_left _ h₃
 rw[←mul_assoc _ D.N _,←mul_assoc _ (u*Census.p) _,←mul_assoc _ u Census.p]
 exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ Census.p_pos.le) D.height)
end Iris71.Geo
end
end

/- AtlasAxisFlat71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{w u:ℚ}{Q N D₀:R}
theorem axis_piece(pk:n0aC g s t h)(tc:Tuning72 c h)(pr:c.L≤72936)(sub:Γ⊆t)
  (hr:AxisRead P F w)(r:AxisRate w u)
  (p:Flow.Probe P F Q N D₀)(hn:Q∉P)
  (hj:J.IsPrime)(hJ:dim J=2)(hl:P≤J)(hm:Q∈J)
  (hj':surfaceJ J≤3490000)(hn':surfaceN J<p7000)
  (Δ:Finset K)(hΔ:Δ⊆Γ)(hz:On g s J Δ):(Δ.card:ℚ)≤axisBill u J:=by
 by_cases hi:seedIdeal J= ⊥
 · obtain⟨k,hk⟩:=hr Q N D₀ p hn J hj hJ hl hm hi
   have hq:=r.price pr
    (hk.flat72 hj hJ hi hj' hn' hz pk tc (hΔ.trans sub) pr r.ceiling)
   change _≤u*Census.p*surfaceH J at hq
   apply(sheet_count J hJ.le Δ.card).trans
   rw[surfaceLoss,axisBill]
   linarith only[hq,secondJet_nn hJ]
 exact axis_thin r.seven hj hJ hi hj' hz
def axisPairSum(L:List (Ideal R))(A B:System):=
 (L.map (fun J=>mixed J [A,B])).sum
theorem axis_list(L:List (Ideal R))(u:ℚ):
  (L.map (axisBill u)).sum =
   u*Census.p*(axisPairSum L «Y» S/88024) + axisPairSum L S T +
    800000*(axisPairSum L «Y» T/88024)+38*(axisPairSum L «Y» «Y»/88024^2) := by
 induction L with
 | nil=>simp[axisPairSum]
 | cons J L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  simp only[axisBill,axisPairSum,surfaceN,surfaceH,surfaceJ,secondJet,List.map_cons,List.sum_cons]
  ring
end Iris71.Geo
end
end

/- AtlasAxisCuts71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{Q N D₀:R}{k:ℚ}{L:List (Ideal R)}
structure AxisSums(L:List (Ideal R)) (P:Ideal R) (F:R) (k:ℚ):Prop where
 count:axisPairSum L S T≤k*degreeG P
 front : axisPairSum L «Y» S/88024 ≤ k*degreeI P+planeB F*degreeG P
 reverse : axisPairSum L «Y» T/88024 ≤ k*degreeJ P+planeA F*degreeG P
 jets : axisPairSum L «Y» «Y»/88024^2 ≤ k*thirdJet P+planeA F*degreeI P+planeB F*degreeJ P
theorem axis_sums(hp:Parent P true)(r:Flow.Probe P F Q N D₀)(q:Divisor P Q 2 L)
  {v:ℚ}(hx:θ*(planeX F:ℚ)≤v)(hy:(planeY F:ℚ)+1≤v):
  AxisSums L P F (v/θ):=by
 have hd:=hp.size.le
 have hy':(↑(planeY F+1):ℚ)≤v:=by simpa using hy
 have ht (A B:System) (ha:Good A) (hb:Good B):
   axisPairSum L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
    ((planeA F:ℚ)*mixed P [S,A,B]+(planeB F:ℚ)*mixed P [T,A,B]):=
  (q.globals _ _ (repeat_pair ha hb) rfl (budget_good ..) r.polar.budget).trans
   (budget_bound (repeat_pair ha hb) hd hx hy' _ _)
 constructor
 · have hq:=ht S T S_good T_good
   rw[seeds_left hp.prime hp.size hp.seeds,seeds_right hp.prime hp.size hp.seeds,
    mul_zero,mul_zero,zero_add,add_zero] at hq
   exact hq
 · have hq := ht «Y» S jet_good S_good
   rw[edge_square hp.prime hp.size (seed_first hp.seeds) jet_good,rotate3 hd T_good jet_good S_good] at hq
   rw[degreeI,degreeG]
   linarith only[hq]
 · have hq := ht «Y» T jet_good T_good
   rw[axis_zero hp jet_good,rotate3 hd S_good jet_good T_good,axis_cross hp] at hq
   rw[degreeJ,degreeG]
   linarith only[hq]
 have hq := ht «Y» «Y» jet_good jet_good
 rw[rotate3 hd S_good jet_good jet_good,rotate3 hd T_good jet_good jet_good] at hq
 rw[thirdJet,degreeI,degreeJ]
 linarith only[hq]
end Iris71.Geo
end
end

/- AtlasAxisBound71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
structure AxisBounds(P:Ideal R) (F:R):Prop where
 one:1≤degreeG P
 width:degreeG P≤228
 front:0≤degreeI P
 reverse:0≤degreeJ P
 maxI:degreeI P≤1270
 maxJ:degreeJ P≤16480
 seedA:(planeA F:ℚ)≤11800
 paired:(planeA F:ℚ)*degreeG P≤11800*93
 seedB:(planeB F:ℚ)≤183/100*degreeI P
theorem height_axis{b:ℕ}{y:ℚ}(hd:1≤d)
  (h:(2*θ-θ^2)*((d:ℚ)*b)≤y):(b:ℚ)≤183/100*y:=by
 have hb:=Nat.cast_nonneg (α:=ℚ) b
 have hk:=le_mul_of_one_le_left hb (show(1:ℚ)≤d by exact_mod_cast hd)
 unfold θ at h
 linarith only[h,hb,hk]
end Iris71.Geo
end
end
/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{k u:ℚ}{L:List (Ideal R)}
theorem AxisBounds.jets(b:AxisBounds P F)(hp:Parent P true):
  thirdJet P≤161000000:=by
 have h₀:=degreeG_nn hp
 have hl:0≤degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[Lines.A,Lines.B]) h₀)
 have hu:degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P≤17750+89*degreeG P:=by
  rw[Lines.A,Lines.B];linarith only[b.maxI,b.maxJ,h₀,b.width]
 have hh:=(axis_index hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*degreeG P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
theorem AxisBounds.jets_high(b:AxisBounds P F)(hp:Parent P true)(ht:20≤degreeG P):
  thirdJet P≤90000000:=by
 have h₀:=degreeG_nn hp
 have hl:0≤degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[Lines.A,Lines.B]) h₀)
 have hu:degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P≤17750+89*degreeG P:=by
  rw[Lines.A,Lines.B];linarith only[b.maxI,b.maxJ,h₀,b.width]
 have hh:=(axis_index hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*degreeG P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one,ht]
structure AxisExtra(L:List (Ideal R)):Prop where
 count:axisPairSum L S T≤20520
 reverse : axisPairSum L «Y» T/88024 ≤ 3490000
 jets : axisPairSum L «Y» «Y»/88024^2 ≤ 14700000000
theorem AxisSums.extra(h:AxisSums L P F k)(b:AxisBounds P F)
  (hp:Parent P true)(hk:0≤k)(hr:k≤90∨k≤144∧20≤degreeG P∧degreeG P≤46):AxisExtra L:=by
 have hs:(planeB F:ℚ)≤2330:=by linarith only[b.seedB,b.maxI]
 rcases hr with hk'|⟨hk',ht,hw⟩
 · constructor
   · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
   linarith only[h.jets,mul_le_mul hk' (b.jets hp)
    (show 0≤thirdJet P from div_nonneg
     (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
 · constructor
   · exact h.count.trans ((mul_le_mul hk' hw (degreeG_nn hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
   linarith only[h.jets,mul_le_mul hk' (b.jets_high hp ht)
    (show 0≤thirdJet P from div_nonneg
     (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
theorem AxisExtra.total(e:AxisExtra L)(h:AxisSums L P F k)(hu:0≤u):
  (L.map (axisBill u)).sum ≤
   u*Census.p*(k*degreeI P+planeB F*degreeG P)+3500000000000:=by
 rw[axis_list]
 linarith only[e.count,e.reverse,e.jets,
  mul_le_mul_of_nonneg_left h.front (mul_nonneg hu Census.p_pos.le)]
end Iris71.Geo
end
end

/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{w u v:ℚ}{L:List (Ideal R)}{J:Ideal R}
theorem AxisExtra.piece(a:AxisExtra L)(hd:∀J∈L,dim J=2)(hj:J∈L):
  surfaceJ J≤3490000∧surfaceN J<p7000:=by
 constructor
 · have h₀ := list_bound (f:=fun C => mixed C [«Y»,T]) hj
    (fun C hc=>mixed_nonneg (repeat_pair jet_good T_good) (hd C hc).le)
   exact(div_le_div_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤88024)).trans a.reverse
 have h₀:=list_bound (f:=fun C=>mixed C [S,T]) hj
  (fun C hc=>mixed_nonneg (repeat_pair S_good T_good) (hd C hc).le)
 exact(h₀.trans a.count).trans_lt (by norm_num[p7000])
theorem axis_sum(hp:Parent P true)(pk:n0aC g s t h)(tc:Tuning72 c h)
  (pr:c.L≤72936)(sub:Γ⊆t)(onP:On g s P Γ)
  (p:PlaneLaw P F d)(hy:1≤planeY F)(hn:ParentProbe P F)
  (b:AxisBounds P F)(hr:AxisRead P F w)(r:AxisRate w u)
  (hx:θ*(planeX F:ℚ)≤v)(hy':(planeY F:ℚ)+1≤v)(hv:v/θ≤90∨v/θ≤144∧20≤degreeG P∧degreeG P≤46):
  (Γ.card:ℚ)≤u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000:=by
 obtain⟨Q,N,D₀,a,hn⟩:=hn hy
 obtain⟨L,hL⟩:=proper_cut hp.prime hn (show dim P=2+1 from hp.size)
 have hs:=axis_sums hp a hL hx hy'
 have h₀:0≤v:=by linarith only[hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
 have he:=hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
 apply le_trans _ (he.total hs (by linarith only[r.seven]))
 have hl:=div_sum hL hp.prime hp.size hn onP
  (fun x hx'=>a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
  (price:=axisBill u)
 rw[one_mul] at hl
 apply hl
 intro J hJ Δ hΔ hz
 obtain⟨hj,hj₁,hj₂,hj₃⟩:=hL.has J hJ
 obtain⟨ht,hk⟩:=he.piece (fun M hM=>(hL.has M hM).2.2.2) hJ
 rw[one_mul]
 exact axis_piece pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}

structure Fence72(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*degreeG P
 front:E*degreeI P=4*Lines.B*(r.H-r.G/2)
 back:E*degreeJ P=4*Lines.A*(r.J-r.G/2)
 left:r.H≤1460
 right:r.J≤1460
 wide:1595/100≤E∨(r.H≤207∧r.J≤207 ∧
  (Iris71.Geo.Classified .full P→ r.G≤75)∧(Iris71.Geo.Classified .front P→ r.H≤64))
 full:Iris71.Geo.Classified .full P→ r.G≤365
 first:Iris71.Geo.Classified .front P→ r.H≤640
 second:Iris71.Geo.Classified .back P→ r.J≤640

namespace Fence72
variable(a:Fence72 r P E)
include a

theorem bound(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  AxisBounds P F∧planeA F≤11000∧planeB F≤2000∧degreeG P≤185:=by
 have ha:=height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
 have hb:=height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
 have hi:0≤degreeI P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
 have hj:0≤degreeJ P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤degreeG P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[Lines.A,Lines.B] at h₁ h₂
 have hl:degreeG P≤185∧degreeI P≤1270∧degreeJ P≤16480:=by
  rcases a.wide with he|⟨hh,hj',_⟩
  · have hs:=mul_le_mul_of_nonneg_right he h₀
    have ht:=mul_le_mul_of_nonneg_right he hi
    have hu:=mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,h₀]
    linarith only[hu,h₂,a.right,hd,hs,h₀]
  have hs:=mul_le_mul_of_nonneg_right a.size h₀
  have ht:=mul_le_mul_of_nonneg_right a.size hi
  have hu:=mul_le_mul_of_nonneg_right a.size hj
  constructor
  · linarith only[ht,h₁,hh,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,hh,hd,hs,h₀]
  linarith only[hu,h₂,hj',hd,hs,h₀]
 have hm:(planeA F:ℚ)≤11000∧(planeA F:ℚ)*degreeG P≤11800*93:=by
  by_cases h:500≤planeA F
  · have hx:(planeA F:ℚ)≤11000∧degreeG P≤93:=by
     rcases a.wide with he|⟨_,hj',_⟩
     · have hs:=mul_le_mul_of_nonneg_right he h₀
       have hu:=mul_le_mul_of_nonneg_right he hj
       constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
     have hs:=mul_le_mul_of_nonneg_right a.size h₀
     have hu:=mul_le_mul_of_nonneg_right a.size hj
     constructor<;>linarith only[hu,h₂,hj',hd,hs,h₀,hj,ha]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(planeA F:ℚ)≤500:=by exact_mod_cast (show planeA F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤planeB F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(planeB F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega

end Fence72
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasAxisRoom71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{a b v u k i y:ℚ}
structure AxisRoom(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 spare:149/20*v≤y
 price:i≤17/20*(y-149/20*v)
theorem AxisRoom.low(q:AxisRoom v i y):7≤y:=
 by linarith only[q.one,q.spare]
theorem AxisRoom.prod(q:AxisRoom v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem axis_base(hv:1≤v)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hb:b≤18)
  (h:u*Census.scale≤40*v*Census.p*(2/θ*i+b*v)+3500000000000):
  u≤val 8400*(y+35)*y:=by
 have hv':0≤v:=by linarith only[hv]
 have hy':0≤y:=by linarith only[hv,hy]
 have hm:2/θ*i+b*v≤714/100*y-203/10*v:=by
  rw[θ];linarith only[mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
 have hp:=mul_le_mul_of_nonneg_left hm hv'
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,sq_nonneg (714*y-4060*v),hy,hv,(show(50:ℚ)≤2*y^2 by nlinarith only[hv,hy])]
theorem axis_short(hv:1≤v)(hv':v≤12)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hn:0≤ i)(hb:b≤183/100*i)(hk:k≤25)
  (h:u*Census.scale≤34*v*Census.p*(k*i+b*v)+3500000000000):
  u≤val 6000000*y:=by
 have hv₀:0≤v:=by linarith only[hv]
 have hm:k*i+b*v≤47*i:=by
  have h₀:=mul_le_mul_of_nonneg_right hb hv₀
  linarith only[mul_le_mul_of_nonneg_right hk hn,h₀,mul_le_mul_of_nonneg_right hv' hn,hn]
 have hp:=mul_le_mul hm hv' hv₀ (by linarith only[hn])
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,hy,hi,hv]
end Iris71.Geo
end
end

/- AtlasAxisHeavy71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{a b v u k i y n x:ℚ}
theorem axis_heavy(q:AxisRoom v i y)(hx:y≤x)
  (h:n*Census.scale≤u*v*Census.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.spare,hx,hv]
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[q.low,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem AxisRoom.medium(q:AxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem AxisRoom.large(q:AxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Fence72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}

theorem proper(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (pk:n0aC g w t h)(tc:Tuning72 φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*Census.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((Iris71.Geo.Classified .full P∨Iris71.Geo.Classified .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[Lines.B] at hf
 have hg:=a.degree
 have h₀:0≤degreeG P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*degreeG P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:degreeI P≤1171/1000*(r.H-10751/2000*degreeG P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:1595/100≤E):AxisRoom (degreeG P) (degreeI P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=axis_read_high a.par p hy (by by_cases hf:planeY F=1<;>[exact .inr (hx hf);omega])

 by_cases h:2≤planeY F∨6≤planeX F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':degreeG P≤23:=by
    rcases a.wide with he'|hs
    · linarith only[mul_le_mul_of_nonneg_right he' h₀,a.full hc,hg]
    linarith only[h₁,hg,hs.2.2.1 hc]
   have hfc:=p.fee_le a.par.size
   have hy':=(Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(planeX F:ℚ)≤degreeG P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
   have hk:(degreeG P+1)/θ≤90:=by rw[θ];linarith only[hv']
   have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) (Or.inl hk))
   rcases a.wide with h₃|h₃
   · exact .inr ⟨.inl hc,fun _ h=>(room' h₃).large b.seedB hs h⟩
   have hu:degreeG P≤7:=by linarith only[h₁,hg,h₃.2.2.1 hc]
   exact(not_le.mpr high (axis_short b.one (by linarith only[hu]) hm he b.front b.seedB
    (by unfold θ;linarith only[hu]) hs)).elim
 have hx':θ*(planeX F:ℚ)≤2:=by
  unfold θ
  linarith only[show(planeX F:ℚ)≤5 by exact_mod_cast (show planeX F≤5 by omega)]
 have hy':(planeY F:ℚ)+1≤2:=by rw[show planeY F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:planeB F≤18
 · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
    (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':degreeG P≤82:=by
  rcases a.wide with he'|hs
  · linarith only[(room' he').spare,a.first hc,mul_le_mul_of_nonneg_right he' h₀,
     hg,hf,h₂,b.front]
  linarith only[hm,hs.2.2.2 hc]
 have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
 rcases a.wide with h₃|h₃
 · exact .inr ⟨.inr hc,fun _ h=>(room' h₃).medium b.seedB hs h⟩
 exact(not_le.mpr high (axis_short b.one (by linarith only[hm,h₃.2.2.2 hc]) hm he b.front b.seedB
  (by norm_num[θ]) hs)).elim
end Iris71.Certificate.Corridor.Section.Fence72
end
end

end

section
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
variable{E:ℚ}{D:Certificate.Interval.Terms E}

theorem second_grows(F:R):secondPane.rate F≤ secondProjection.rate F:=by
 rw[second_eq,Projection.rate,seed_wt]
 change _≤3/4*intrinsic F+(planeA F:ℚ)*88024/(4*((3119999:ℕ)+1:ℚ))
 apply add_le_add le_rfl
 rw[show(planeA F:ℚ)/(4*Dual.A)=(planeA F:ℚ)*(1/(4*Dual.A)) by ring,
  mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (by norm_num[Dual.A]) (Nat.cast_nonneg _)

def n0ao(v:Family)(P:Ideal R):=n0ac v P∧(v= .back→ Classified .back P)

theorem n0ao.screens{v:Family}(hv:n0ao v P)
  (g:D.g.Y=topRate)(h:D.h.Y=halfTop):
  (v.strongG→ baseProjection.Screen D.g P) ∧
  (v.strongH→firstProjection.lens.Screen D.h P) ∧
  (v.strongJ→secondProjection.lens.Screen D.h P):=by
 cases v with
 | full=>
  have f:Classified .full P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨fun _=>⟨F,d,q,g.le.trans ht⟩,
   fun _=>⟨F,d,q,h.le.trans ((top_half (l:=firstPane) ht).trans (first_grows F))⟩,
   fun _=>⟨F,d,q,h.le.trans ((top_half (l:=secondPane) ht).trans (second_grows F))⟩⟩
 | front=>
  have f:Classified .front P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.strongG],fun _=>⟨F,d,q,h.le.trans (le_trans ht (first_grows F))⟩,
   by simp[Family.strongJ]⟩
 | back=>
  rcases hv.2 rfl with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.strongG],by simp[Family.strongH],
   fun _=>⟨F,d,q,h.le.trans (le_trans ht (second_grows F))⟩⟩
 | weak | base=>simp[Family.strongG,Family.strongH,Family.strongJ]

variable{G C M:ℕ}{N:Net Ω (Fin 5)}{tab:Layers (Dual.val M)}
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{U:Motion}

theorem WindowSurvey.tightRight(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:secondProjection.lens.TightSource N C U tab I w t n):
  U.Timed (secondProjection.lens.cutoff U) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_,h.sectioned
  ⟨orderT,alignT,rfl⟩ ss.box ss.massWitness,ss.clockSlices hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reverseSynchronized hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,hj,he,u⟩:=ss.right.layer i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.same u.four,
    h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical

def AtTick(M:ℕ)(i:Bin)(p:Sheet)(F:Motion)(cut:ℚ)(mode:ℕ)
  (a:Span→ℕ)(factor:ℕ)(xx:ℕ→ℕ):Prop:=
 ∀{L:Layers (value M)} {I:Finset (Ideal R)} {w t n:Ideal R→ℚ},
  PayTable L 8192 100000000 (maxClock i xx) →
  F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo) →
  ∀j≤p.n,a (p.row j)<factor*(p.row j).C →
   AtMass I w t (value (a (p.row j))) (value (p.tick j+1))

def OuterTick(M:ℕ)(i:Bin)(p:Sheet)(E:ℚ)(xx:ℕ→ℕ):Prop:=
 ∀{L:Layers (value M)} {I:Finset (Ideal R)} {w t:Ideal R→ℚ},
  PayTable L 8192 100000000 (maxClock i xx) →
  CoarseSource L (value 215000) (value i.gap) (E*Dual.V) I w t →
  ∀j≤p.n,AtMass I w t (value (p.row j).C) (value (p.tick j+1))

def backMotion(q:Motion):Motion:={q with gain:=1000/1000}

theorem AtTick.reverse{M:ℕ}{i:Bin}{p:Sheet}{F:Motion}{xx:ℕ→ℕ}
  (h:AtTick M i p F (firstProjection.lens.cutoff F) 5 Span.H 1 xx)
  (hone:F.gain=1000/1000):
  AtTick M i p (backMotion F) (secondProjection.lens.cutoff (backMotion F)) 5 Span.J 1 xx:=by
 have eq:backMotion F=F:=by unfold backMotion;rw[←hone]
 rw[eq]
 intro L I w t n hp ht j hj hh
 have hj':(p.row j).H≤(p.row j).J:=le_max_left _ _
 exact(h hp ht j hj (lt_of_le_of_lt hj' hh)).mono (val_le.mpr hj') le_rfl

structure TickBook{E:ℚ} (M:ℕ) (i:Bin) (p:Sheet)
  (a b:Iris71.Certificate.Interval.Terms E)(xx:ℕ→ℕ):Prop where
 highG:b.g.Y=topRate
 highH:b.h.Y=halfTop
 fg:b.g.f=3/100
 fh:b.h.f=303/10000
 budget:b.g.A=a.g.A
 limit:b.g.L=a.g.L
 full:AtTick M i p b.g (baseProjection.cutoff b.g) 3 Span.G 2 xx
 strong:AtTick M i p b.h (firstProjection.lens.cutoff b.h) 5 Span.H 1 xx
 reverse:AtTick M i p (backMotion b.h) (secondProjection.lens.cutoff (backMotion b.h))
  5 Span.J 1 xx
 weak:AtTick M i p a.g (baseProjection.cutoff a.g) 3 Span.g 2 xx
 half:AtTick M i p a.h (firstProjection.lens.cutoff a.h) 5 Span.h 1 xx
 outer:OuterTick M i p E xx

theorem Trail.atTick{M d h:ℕ}{i:Bin}{p:Sheet}
  {v:Trail}{rt pt xx:ℕ→ℕ}{u:Span→ℕ}
  {F:Motion}{cut:ℚ}{cfg:DualRate}{mode:ℕ}
  (hi:i.check=true)(hD:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hC:cfg.Valid F 100000000 cut)(audit:v.test i M d u h cfg rt pt xx p=true):
  AtTick M i p F cut mode u h xx:=by
 intro L I w t N hx H j hj hcap
 simp only[Trail.test,Bool.and_eq_true] at audit
 obtain⟨hc,hx₀⟩:=audit
 have hit:=allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
 rw[ite_eq_left hcap] at hit
 obtain⟨hs,hδ,hδs⟩:=span_limits hi
 exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hx hC hc hit

theorem Bundle72.onOuter{E:ℚ}{a:Interval.Terms E}{i:Bin}{p:Sheet}
  {M:ℕ}{xx:ℕ→ℕ}{v:Bundle72}(h:v.outer M i p a.hl xx=true):
  OuterTick M i p E xx:=by
 intro L I w t hx H j hj
 have hit:=allN_eq.mp h j (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true] at hit
 obtain⟨hz,hp⟩:=hit
 rw[←a.hc.heavy,←a.hc.volume] at H
 have hw:=Ribbon.Store.payOuter H Ribbon.Store.average hx a.hv hp
 exact fun J hJ hpos hmass=>
  (val_le.mpr (of_decide_eq_true hz)).trans (hw J hJ hpos hmass)

def Correct{E:ℚ}(a b:Interval.Terms E):Prop:=
 n0ar a∧a.g.f=3/100∧a.h.f=303/10000∧b.g.Y=topRate∧b.h.Y=halfTop ∧
  b.g.f=3/100∧b.h.f=303/10000∧b.g.A=a.g.A∧b.g.L=a.g.L

theorem Stamped.onSheet{k M:ℕ}{E:ℚ}{a b:Interval.Terms E}
  {i:Bin}{p:Sheet}{d:Docket}(r:Stamped k M i p a b d)
  (hi:i.check=true)(hc:Correct a b)(hone:b.h.gain=1000/1000):
  TickBook M i p a b (d.parcel.cap i):=by
 obtain⟨u,hu⟩:=r
 simp only[Bundle72.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩:=hu
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=hc
 exact⟨yg,yh,fg,fh,ha,hl,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic b.gv hG,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH,
  AtTick.reverse (Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH) hone,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic a.gv hg,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic a.hv hh,
  Bundle72.onOuter (a:=a) ho⟩
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{i j:Iris71.Certificate.Corridor.Bin}{p:Sheet}{a b:Iris71.Certificate.Interval.Terms E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{t w:Ideal R→ℚ}

theorem takeTick{cost z:ℕ}(h:AtMass I w t (value cost) (value (z+1)))
  (hp:P∈I)(ht:t P≤value z):w P≤value cost:=
 h.single (val_nn _) hp (ht.trans_lt (rat_lt Dp (Nat.lt_succ_self z)))

theorem AtTick.single{F:Motion}{cut:ℚ}{mode factor j:ℕ}{u:Span→ℕ}
  {n:Ideal R→ℚ}(c:AtTick M i p F cut mode u factor xx)
  (hx:PayTable L 8192 100000000 (maxClock i xx))
  (s:F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hp:P∈I)(hj:j≤p.n)(ht:t P≤value (p.tick j))
  (h:w P≤factor*value (p.row j).C):w P≤value (u (p.row j)):=by
 rcases lt_or_ge (u (p.row j)) (factor*(p.row j).C) with he|he
 · exact takeTick (c hx s j hj he) hp ht
 apply h.trans
 rw[←show value (factor*(p.row j).C)=factor*value (p.row j).C by
  unfold value rat;rw[Nat.cast_mul,mul_div_assoc]]
 exact val_le.mpr he

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{i j:Iris71.Certificate.Corridor.Bin}{p:QuotePanel}{a b:Iris71.Certificate.Interval.Terms E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
variable{v:Family}

theorem Register.single(reg:Register N C E i I ax row)(hp:P∈I):
  Register N C E i {P} ax row:=by
 have hsub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 exact⟨fun P h=>reg.time P (hsub h),fun P h=>reg.stop P (hsub h),
  fun P h=>reg.samples P (hsub h),fun P h=>reg.idle P (hsub h),
  fun P h=>reg.parent P (hsub h),fun P h=>reg.start P (hsub h),
  fun P h=>reg.jet P (hsub h),fun P h=>reg.first P (hsub h),fun P h=>reg.second P (hsub h)⟩

theorem Register.tick{lanes:List Iris71.Certificate.Corridor.Bin}(reg:Register N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:Selection N G C E L f lanes i j)
  (hc:TickBook M i p.sheet a b xx)(hx:PayTable L 8192 100000000 (maxClock i xx))
  (inv:Lens.Invoices a.g I id (fun J=>(row J).N))
  (hg:n0ar a)(fg:a.g.f=3/100)(fh:a.h.f=303/10000)
  (hv:n0ao v P)(o:Section.OpenGroup p (row P))
  (low:(row P).G/2≤(row P).H)
  (sG:v.strongG→ baseProjection.Rebates b.g {P} id (fun J=>(row J).G))
  (sH:v= .full→firstProjection.lens.Rebates b.h {P} id (fun J=>(row J).H))
  (wG:v.useG→ baseProjection.Rebates a.g {P} id (fun J=>(row J).G) ∨
   ∀j≤p.sheet.n,2*(p.sheet.row j).C≤(p.sheet.row j).g)
  (wH:v.useH→firstProjection.lens.Rebates a.h {P} id (fun J=>(row J).H)):
  Section.CapsAt p (Section.WithGrade (row P) v):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact firstProjection.actual_nn s.survey.scale.large (reg.parent P hp hn)
 have cost:(3:ℚ)/100*(row P).G≤(row P).N ∧
   303/10000*(row P).H≤(row P).N∧303/10000*(row P).J≤(row P).N:=by
  have hi:=o.2.2.1
  have hj:=o.2.2.2
  norm_num[Dual.val,Dual.unit,rat] at hi hj
  exact⟨by linarith only[low,hi],by linarith only[nn,hi],hj.le⟩
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:Motion} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.Invoices F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall hcost J hJ hmem
  rw[ha]
  rw[hl] at hcost
  exact inv U hu hq hsmall hcost J (hJ.trans sub) hmem
 have mv:=hv.1.directions hg
 have sv:=hv.screens (D:=b) hc.highG hc.highH
 have right:secondProjection.lens.Compatible (backMotion b.h) E:=
  ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
 have sho:=s.survey
 have outerH:=reg.outer sho s.located.valid firstProjection Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.located.valid secondProjection Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.sheet.tick j) at ht
 have hH:(row P).H≤value (p.sheet.row j).C:=takeTick (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.sheet.row j).C:=takeTick (hc.outer hx outerJ j hj) hp ht
 have hG:(row P).G≤(↑(2:ℕ):ℚ)*value (p.sheet.row j).C:=by
  norm_num;linarith only[low,hH]
 have hH':=hH.trans_eq (one_mul _).symm
 have hJ':=hJ.trans_eq (one_mul _).symm
 have here:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 refine⟨?_,?_,?_,?_,?_,hH,hJ⟩
 · change (if v.strongG then (row P).G else 0)≤_
   split
   · next hu=>
      have src:=single.tight sho Lens.flight_thin b.gm b.gc
       (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
        rw[hc.fg];exact cost.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
   exact val_nn _
 · change (if v.strongH then (row P).H else 0) ≤
    value (if v= .front then (p.sheet.row j).J else (p.sheet.row j).H)
   split
   · next hu=>
      by_cases hfull:v= .full
      · rw[if_neg (show v≠ .front by simp[hfull])]
        have src:=single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
         (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (sH hfull) (by
          intro J hJ _
          have eJ:J=P:=mem_singleton.mp hJ
          subst J
          refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
          rw[hc.fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
      have hf:v= .front:=by
       cases v<;>simp[Family.strongH] at hu hfull ⊢
      rw[if_pos hf]
      have cp:firstProjection.lens.Compatible (backMotion b.h) E:=
       ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
      have src:=single.tight (F:=backMotion b.h) sho (Lens.project_thin firstProjection) b.hm cp
       (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (firstProjection.lens.rebate_free (by norm_num[backMotion])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
        simpa only[backMotion,hc.fh] using cost.2.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightLeft s.located.lower src) here hj ht hH'
   exact val_nn _
 · change (if v.strongJ then (row P).J else 0)≤_
   split
   · next hu=>
      have src:=single.tight (F:=backMotion b.h) sho (Lens.project_thin secondProjection) b.hm right
       (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (secondProjection.lens.rebate_free (by norm_num[backMotion])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
        simpa only[backMotion,hc.fh] using cost.2.2)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightRight s.located.lower src) here hj ht hJ'
   exact val_nn _
 · change (if v.useG then (row P).G else 0)≤_
   split
   · next hu=>
      by_cases safe:2*(p.sheet.row j).C≤(p.sheet.row j).g
      · have hl:=val_le.mpr safe
        rw[val_scale] at hl
        exact hG.trans hl
      have rebate:=(wG hu).resolve_right (fun h=>safe (h j hj))
      have src:=single.tight sho Lens.flight_thin a.gm a.gc
       (hz (F:=a.g) rfl rfl) Entry.G rebate (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
        rw[fg];exact cost.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
   exact val_nn _
 · change (if v.useH then (row P).H else 0)≤_
   split
   · next hu=>
      have src:=single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
       (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (wH hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
        rw[fh];exact cost.2.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
   exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

def n0as:Prop:=
 ∀{g w t h m N rows i j},(s:Scene g w t h m N rows i j) →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  let C:=(panel h m).cost h*1000
  let Δ:=keepOnly N C i t cut
  let plan:=n35O h m s.high
  ∀P∈sponsors N C i Δ cut,
   let r:=postedRow N C i plan.terms Δ cut P
   P≠ ⊥ → OpenGroup (venue (band h m) i) r →
   ∃v:Dual.Family,n0ao v P∧ParentCase (venue (band h m) i) (WithGrade r v) P


end Atlas71.Physical.Mixed.Numeric
end

end

section
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

theorem n2Mk:n0aA:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=n35O h m s.high
 let pick:=choose N C i plan.terms Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have loc:=s.sel.located
 have hq:=quoted_at hk loc.row
 have reg:=q.register ((panel h m).slope/1000) pick loc.gap
 have hc':Correct plan.terms plan.strong:=
  ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
 have hb:=(plan.stamped i loc.row).onSheet loc.valid hc' plan.strongHOne
 obtain⟨d,hc,hd⟩:=plan.bound
 have inv:=q.invoices s.data s.count ⟨by have:=s.low;omega,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
 have ok:=plan.ordered i loc.row
 simp only[Docket.ok,Bool.and_eq_true] at ok
 have pay:=expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
 intro _ _ _ P hp _ hn ho
 intro v hv hback
 have hm:=q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
 exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 ⟨hv,hback⟩ ho hm.low
  (fun _=>baseProjection.rebate_free (by rw[plan.strongGOne];norm_num))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.strongHOne];norm_num))
  (fun _=>Or.inl (baseProjection.rebate_free (by rw[plan.weakGOne];norm_num)))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.weakHOne];norm_num))

end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72

def tree:ℕ→ℕ→Bounds
 | 0=>forest0
 | 1=>forest1
 | 2=>forest2
 | 3=>forest3
 | _=>forest4

def Pass(k:ℕ)(b:QuotePanel):Prop:=
 Checks b.sheet.law.tax∧8400≤b.sheet.law.tax.proper∧157≤b.sheet.law.tax.curve ∧
 (k=4→(b.sheet.row b.sheet.n).C≤207*unit∧(b.sheet.row b.sheet.n).G≤75*unit ∧
  (b.sheet.row b.sheet.n).J≤64*unit)
instance (k:ℕ) (b:QuotePanel):Decidable (Pass k b):=by unfold Pass;infer_instance

def Aligned(k:ℕ)(b:QuotePanel):=b.sheet.book=tree k∧Pass k b
theorem nextEdge{k:ℕ}{l:List Bin}{i:Bin}
  (h:Aligned k (venue k i))
  (next:∀j∈l,Aligned k (venue k j)):
  ∀j∈i::l,Aligned k (venue k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem edgeBand0:∀i∈Settlement.lane 0,Aligned 0 (venue 0 i):=
 fun _ h=>by simp[Settlement.lane] at h
theorem edgeBand1:∀i∈Settlement.lane 1,Aligned 1 (venue 1 i):=
 nextEdge (i:=b1_0) (show Aligned 1 n3gh from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_1) (show Aligned 1 n3gr from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_2) (show Aligned 1 n3fZ from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_3) (show Aligned 1 n3f8 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_4) (show Aligned 1 n3gi from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_5) (show Aligned 1 n3gs from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_6) (show Aligned 1 n3f0 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_7) (show Aligned 1 n3f9 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_8) (show Aligned 1 n3gj from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_9) (show Aligned 1 n3gt from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_10) (show Aligned 1 n3f1 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_11) (show Aligned 1 n3ga from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_12) (show Aligned 1 n3gk from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand2:∀i∈Settlement.lane 2,Aligned 2 (venue 2 i):=
 nextEdge (i:=b2_0) (show Aligned 2 n3gu from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_1) (show Aligned 2 n3f2 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_2) (show Aligned 2 n3gb from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_3) (show Aligned 2 n3gl from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_4) (show Aligned 2 n3gv from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_5) (show Aligned 2 n3f3 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_6) (show Aligned 2 n3gc from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_7) (show Aligned 2 n3gm from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_8) (show Aligned 2 n3gw from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_9) (show Aligned 2 n3f4 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_10) (show Aligned 2 n3gd from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand3:∀i∈Settlement.lane 3,Aligned 3 (venue 3 i):=
 nextEdge (i:=b3_0) (show Aligned 3 n3gn from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_1) (show Aligned 3 n3gx from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_2) (show Aligned 3 n3f5 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_3) (show Aligned 3 n3ge from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_4) (show Aligned 3 n3go from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_5) (show Aligned 3 n3fW from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_6) (show Aligned 3 n3f6 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_7) (show Aligned 3 n3gf from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_8) (show Aligned 3 n3gp from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_9) (show Aligned 3 n3fX from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_10) (show Aligned 3 n3f7 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_11) (show Aligned 3 n3gg from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_12) (show Aligned 3 n3gq from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand4:∀i∈Settlement.lane 4,Aligned 4 (venue 4 i):=
 nextEdge (i:=b4_0) (show Aligned 4 n3fY from ⟨rfl,by decide+kernel⟩) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem edgeAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  Aligned k (venue k i):=by
 interval_cases k
 · exact edgeBand0 i hi
 · exact edgeBand1 i hi
 · exact edgeBand2 i hi
 · exact edgeBand3 i hi
 · exact edgeBand4 i hi
end Edge72
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial
open MvPolynomial
theorem seed_positive(p:PlaneLaw P F d)(v:InGraph P F H)(l:TwoLight P)
  (hy:1≤planeY F):1≤planeA F∧1≤planeB F:=by
 obtain⟨G,u⟩:=make_law p v hy
 have hn:tangent F (jetH H)∉P:=axis_det l v
 have h₃:degreeOf 3 (jetH H)≤planeA F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(3:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.bottom _ he).2.2.1
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.1
 have h₄:degreeOf 4 (jetH H)≤planeB F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(4:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.bottom _ he).2.2.2
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.2
 rw[tangent_apply] at hn
 constructor
 · by_contra! ha
   apply hn
   rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H)=0 by omega),
    zero_mul,mul_zero,sub_zero]
   exact P.zero_mem
 by_contra! hb
 apply hn
 rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
  pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H)=0 by omega),
  zero_mul,mul_zero,sub_zero]
 exact P.zero_mem
end Radial
end Iris71.Geo
end
end


noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual

def desk:ℕ→ Panel
 | 0=>desk0
 | 1=>desk1
 | 2=>desk2
 | 3=>desk3
 | _=>desk4

def n2hG:ℕ→ℕ
 | 0=>15959
 | 1=>16374
 | 2=>17484
 | 3=>16095
 | _=>10751

theorem prices{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  (desk k).ok (venue k i).sheet.book (n2hG k)=true:=by
 rw[(Edge72.edgeAt hk hi).1]
 interval_cases k
 · exact voted0
 · exact voted1
 · exact voted2
 · exact voted3
 · exact voted4
end Iris71.Certificate.Corridor.Auction.Port

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}

def n0aE(b:QuotePanel)(P:Ideal R)(r:Entry):=
 ∀{F d},PlaneLaw P F d→1≤planeY F→ ∀{a:Bounds},
  Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick →
  val a.z*r.N≤Lines.B*Plane.fee θ (planeX F) (planeY F) →
  b.sheet.law.AxisPaid a r

theorem Fence72.floors(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  floorG E (planeX F) (planeY F)≤r.G ∧
  Port.height E (planeX F) (planeY F) (planeB F) Lines.B≤r.H ∧
  Port.height E (planeX F) (planeY F) (planeA F) Lines.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:floorG E (planeX F) (planeY F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(planeB F:ℚ)≤degreeI P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerI a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(planeA F:ℚ)≤degreeJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerJ a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,Lines.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,Lines.A] at hh ⊢
 linarith only[hg,hh]

theorem Fence72.voted(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F≤2→4≤planeX F)(hb:1≤planeB F)
  (pay:n0aE b P r)
  (chosen:Port.Covered b.sheet.book E (planeX F) (planeY F) (planeA F) (planeB F) r.N):
  Live72.n0aB b P r:=by
 obtain⟨k,i,hk,ht,path,bid⟩:=chosen
 obtain⟨hG,hH,hJ⟩:=a.floors hv p
 refine⟨Radial.family (planeX F) (planeY F) (planeB F),?_,?_,ParentCase.axis hk ht path
  ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
   bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩⟩
 · unfold Radial.family
   split
   · exact p.full (by omega)
   split
   · exact⟨F,d,p,hy,by omega,hb⟩
   split
   · exact p.front hy (by omega)
   trivial
 · unfold Radial.family;split_ifs<;>simp
 intro hz
 have h:=bid.paid.resolve_left hz
 exact pay p hy h.1 h.2
end Iris71.Certificate.Corridor.Section
end

end
end
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
private theorem seed_point_power(g:Decoders)(w z:K):
  point g w z 4=(point g w z 3)^2130706433:=by
 rw[fourth,third,←map_sub,←map_sub,←map_sub]
 exact map_pow label (z-w) 2130706433

theorem linear_card(Γ:Finset K)(r:I→K)(g:Decoders)(w:K)(H:R)(a b:ℕ)
  (ha:wt (seedF slots 0) H≤a)(hb:wt (seedF slots 1) H≤b)
  (hap:a<2130706433)(he:0<a+2130706433*b)
  (hx:wt (jetF slots) H≤1)(hy:wt (idxF slots) H=2)
  (hh:∀z∈Γ,MvPolynomial.aeval (point g w z) H=0)
  (hi:Set.InjOn g (Γ:Set K))(hd:∀z∈Γ,(g z).natDegree≤132300)
  (hm:∀z∈Γ,178305≤(marks r (g z)).card):
  Γ.card≤500000*a+1000000000000000*b:=by
 have hs (d:Fin 5 →₀ ℕ) (h:d∈H.support):
   d 0+d 1+d 2≤1∧d 3≤a∧d 4≤b:=
  ⟨(le_sup (f:=jetF slots) h).trans hx,
   (le_sup (f:=seedF slots 0) h).trans ha,(le_sup (f:=seedF slots 1) h).trans hb⟩
 have hw:∃d∈H.support,d 2=1:=by
  by_contra! hv
  have hl:wt (idxF slots) H≤1:=by
   refine Finset.sup_le fun d h=> ?_
   change d 1+2*d 2≤1
   have:=(hs d h).1
   have:=hv d h
   omega
  omega
 obtain⟨A,B,C,D,hA,h₀,h₁,h₂,h₃,h₄⟩:=
  Koala29.Cramer.linear_form H hap hs hw
 letI:Algebra K Ω:=label.toAlgebra
 let m:=(algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
  (Polynomial.mapRingHom (algebraMap K L)))
 let φ:Polynomial K →ₐ[K] Ω:={
  m with
  commutes':=by
   intro x
   change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    ((Polynomial.C x).map (algebraMap K L)))=label x
   rw[Polynomial.map_C];rfl }
 have hφ:Function.Injective φ:=
  (algebraMap BaseField Ω).injective.comp
   ((IsFractionRing.injective (Polynomial L) BaseField).comp
    (Polynomial.map_injective _ (algebraMap K L).injective))
 let pt:K→K:=fun z=>z-w
 have hp:Function.Injective pt:=fun _ _ h=>sub_left_inj.mp h
 let U:=Γ.filter fun z=>A.eval (label (pt z))≠0
 have hu:U⊆Γ:=filter_subset _ _
 have hexc:(Γ \ U).card≤a+2130706433*b:=by
  have hn:=label.injective.comp hp
  rw[←card_image_of_injective (Γ \ U) hn]
  apply le_trans _ h₀
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy'
  obtain⟨z,hz,rfl⟩:=mem_image.mp hy'
  apply(Polynomial.mem_roots hA).mpr
  by_contra hn'
  exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn'⟩)
 have hcar:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 have hgood:U.card≤432302*(a+2130706433*b):=by
  apply Koala29.Cramer.ode_card φ hφ A B C D g pt P1.node r hcar hp.injOn
   P1.node.injective.injOn (hi.mono (show U⊆Γ from hu)) (fun z hz=>hd z (hu hz))
   he h₀ h₁ h₂ h₃
  · exact fun z hz=>(mem_filter.mp hz).2
  · intro z hz
    have hpower:point g w z 4=(point g w z 3)^2130706433:=
     seed_point_power g w z
    have h:=hh z (hu hz)
    rw[h₄ _ hpower] at h
    have hW:point g w z 2=φ (Polynomial.hasseDeriv 2 (g z)):=by
     change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
      (Polynomial.hasseDeriv 2 ((g z).map (algebraMap K L))))=_
     rw[Polynomial.hasseDeriv_map];rfl
    have hZ:point g w z 1=φ (g z).derivative:=by
     change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
      (((g z).map (algebraMap K L)).derivative))=_
     rw[Polynomial.derivative_map];rfl
    rw[hW,hZ] at h
    exact h
  · intro z hz
    apply(hm z (hu hz)).trans
    apply Finset.card_le_card
    intro i hi'
    unfold marks at hi'
    exact(@Finset.mem_filter I _ (fun _=>Classical.propDecidable _) _ i).mpr
     ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2⟩
 have hc:=card_sdiff_add_card_eq_card hu
 omega

end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:Decoders}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{F:R}{Q:Motion}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
private theorem linear_shape(hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (h₂:degreeOf 2 F≠0)(hs:firstProjection.lens.magnitude F/Q.Y<Q.gain):
  wt (jetF slots) F≤1∧wt (idxF slots) F=2∧wt (seedF slots 1) F≤1:=by
 have h:=(div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
 rw[hy] at h
 change 3/4*intrinsic F +
  (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ))<1039/1000*halfTop at h
 norm_num[halfTop] at h
 have ht:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤topRate by norm_num[topRate])).trans (high_factor F)
 unfold topRate at ht
 have hb:(0:ℚ)≤wt (seedF slots 1) F:=Nat.cast_nonneg _
 have hx:=Lens.linear_jet h₂ (show intrinsic F<109/100*topRate by
  unfold topRate
  linarith only[hb,h])
 refine⟨hx,le_antisymm ?_ ?_, ?_⟩
 · apply Finset.sup_le
   intro d hd
   have hu:=(Finset.le_sup (f:=jetF slots) hd).trans hx
   change d 0+d 1+d 2≤1 at hu
   change d 1+2*d 2≤2
   omega
 · have ha:=Nat.pos_of_ne_zero h₂
   obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
    (show F.support.Nonempty from by
     by_contra hz
     rw[Finset.not_nonempty_iff_eq_empty] at hz
     simp[MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d=>d 2)
   rw[MvPolynomial.degreeOf_eq_sup,he] at ha
   refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
   change 2≤d 1+2*d 2
   omega
 · by_contra! hc
   have hf:(2:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast Nat.succ_le_of_lt hc
   linarith only[ht,hf,h]

private theorem linear_size(p:Agreement g w Γ h)(hu:h≤1229)
  (hm:¬ Fixed F)(hf:SmallFactor F)
  (hx:wt (jetF slots) F≤1)(hy:wt (idxF slots) F=2)
  (hb:wt (seedF slots 1) F≤1)(hsub:Δ⊆Γ)
  (hz:∀z∈Δ,MvPolynomial.aeval (point g w z) F=0):
  Δ.card≤1002000000000000:=by
 obtain⟨r,U,V,F₀,a,hc,hw,hd⟩:=p
 have ha:=((box_mem slots).mp hf).2.2 0
 change wt (seedF slots 0) F≤3611999 at ha
 have he:0<wt (seedF slots 0) F+2130706433*wt (seedF slots 1) F:=by
  rw[seed_wt,seed_wt]
  change 0<degreeOf 3 F+2130706433*degreeOf 4 F
  unfold Iris71.Geo.Fixed at hm
  omega
 have hg:∀z∈Δ,(g z).natDegree≤132300:=by
  intro z h
  have:=hc.degree z (hsub h)
  omega
 have hs:=Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
  (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
  (hc.inj.mono (show(Δ:Set K)⊆Γ from fun _ h=>hsub h))
  hg (fun z h=>by have:=hw z (hsub h);omega)
 omega

/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1229)
  (hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (U:Finset (Ideal R))(hU:U⊆sponsors N C i Δ cut)
  (cost:∀P∈U,303/10000*weights P≤(registerRow N C i E Δ cut pick P).N):
  ∀F:R,Prime F→ ¬Fixed F→ SmallFactor F→degreeOf 2 F≠0 →
   Q.Y≤firstProjection.lens.magnitude F →
   firstProjection.lens.magnitude F/Q.Y<Q.gain →
   firstProjection.lens.magnitude F/Q.Y<firstProjection.lens.cutoff Q →
   ∀I⊆U,(∀P∈I,F∈id P∧weights P≠0) →
   (∑P∈I,weights P)≤2*Q.E*Q.V*Q.Y^2:=by
 intro F _ hm hf h₂ _ hq _ I hI hi
 obtain⟨hx,ho,ht⟩:=linear_shape hy hg h₂ hq
 let map₀:=home N C i cut
 let B:=I.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (fiber_mem.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.sponsors_on (P:=P) x he F (hi P hP).1
 have hsize:=linear_size p hu hm hf hx ho ht hb hz
 have size:(∑P∈I,(registerRow N C i E Δ cut pick P).N)≤(B.card:ℚ)/Settlement.scale:=by
  unfold B map₀
  rw[card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>netSamples_le _ _
 have lower:(303/10000:ℚ)*(∑P∈I,weights P)≤(B.card:ℚ)/Settlement.scale:=by
  rw[Finset.mul_sum]
  exact le_trans (sum_le_sum fun P hp=>cost P (hI hp)) size
 have upper:(B.card:ℚ)≤1002000000000000:=by exact_mod_cast hsize
 rw[hv,hy]
 unfold Dual.V halfTop
 unfold Settlement.scale at lower
 linarith only[he,lower,upper]

end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
/-- The admissible plane widths leave a gap above the full threshold. -/
theorem PlaneLaw.full_margin(q:PlaneLaw P F d)(ha:topRate≤ intrinsic F):
  (1039:ℚ)/1000*topRate≤ intrinsic F:=by
 rw[q.intrinsic_eq,topRate,Dual.V] at ha ⊢
 have hx:(planeY F:ℚ)≤planeX F:=by exact_mod_cast q.xy
 by_cases hy:2≤planeY F
 · have hu:(2:ℚ)≤planeY F:=by exact_mod_cast hy
   linarith only[hu,hx]
 rcases (show planeY F=0∨planeY F=1 by omega) with he | he
 · rw[he,Nat.cast_zero] at ha ⊢
   by_cases hn:planeX F≤10
   · have hv:(planeX F:ℚ)≤10:=by exact_mod_cast hn
     linarith only[ha,hv]
   have hv:(11:ℚ)≤planeX F:=by exact_mod_cast (show 11≤planeX F by omega)
   linarith only[hv]
 rw[he,Nat.cast_one] at ha ⊢
 by_cases hn:planeX F≤5
 · have hv:(planeX F:ℚ)≤5:=by exact_mod_cast hn
   linarith only[ha,hv]
 have hv:(6:ℚ)≤planeX F:=by exact_mod_cast (show 6≤planeX F by omega)
 linarith only[hv]

theorem full_magnitude(h:Classified .full P)(hf:F≠0)
  (hmem:F∈P)(h₂:degreeOf 2 F=0):
  (1039:ℚ)/1000*halfTop≤firstProjection.lens.magnitude F:=by
 rcases h with he|⟨f,d,q,hq⟩
 · contradiction
 have h₀:=q.full_margin hq
 have hl:=h₀.trans (intrinsic_dvd ((q.test F h₂).mp hmem) hf)
 have hh:=firstProjection.lens.rel F
 change 3/4*intrinsic F≤_ at hh
 have hc:halfTop=3/4*topRate:=by norm_num[halfTop,topRate]
 rw[hc]
 linarith only[hl,hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:Decoders}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:Motion}
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
theorem Regular.full_rebate(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1229)
  (hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈sponsors N C i Δ cut)
  (cost:303/10000*weights P≤(registerRow N C i E Δ cut pick P).N)
  (cls:Iris71.Geo.Classified .full P):
  firstProjection.lens.Rebates Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.heavy
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=full_magnitude cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.linear_rebate p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end
section
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open Settlement Auction
variable{i j:Bin}{h e f k:ℕ}{L:Layers (value M)}
section
open Iris71.Certificate.Interval Iris71.Dual Live72
variable{R₀:Entry}{v:Family}{c:Peak.Concert}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem peak_gates:n0ar billPeak:=⟨rfl,rfl⟩

theorem peak_book{m:Peak.Manifest}{p:Auction.Sheet}
  (ok:Peak.Stamped m i p)(hi:i.check=true):
  TickBook 11168834 i p billPeak strongPeak m.widths:=by
 have hz:dJPeak.Valid (backMotion strongPeak.h) 100000000
   (secondProjection.lens.cutoff (backMotion strongPeak.h)):=by
  have eq:backMotion strongPeak.h=mJPeak:=rfl
  rw[eq]
  have hc:secondProjection.lens.cutoff mJPeak=109/100:=by
   norm_num[Lens.cutoff,Projection.lens,topRate,mJPeak]
  rw[hc]
  exact okJPeak
 refine⟨rfl,rfl,rfl,rfl,rfl,rfl,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeak.gv ok.strong,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeak.hv ok.high,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak.gv ok.base,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak.hv ok.front,?_⟩
 intro tab pool w t hx source n hn
 exact ok.boundary hx source (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).1

theorem admitPeak(hv:n0ac v P)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀):AdmitGrade billPeak P (WithGrade R₀ v):=by
 have hf:=o.2.2.1
 norm_num[Dual.val,Dual.unit,rat] at hf
 obtain⟨hg,hh⟩:=hv.directions peak_gates
 constructor
 · unfold Entry.g
   split
   · next h₀=>
      intro _
      refine⟨hg h₀,?_⟩
      change 3/100*R₀.G≤R₀.N
      linarith only[hf,h.low]
   exact fun h₀=>(h₀ rfl).elim
 unfold Entry.h
 split
 · next h₀=>
    intro _
    refine⟨hh h₀,?_⟩
    change 303/10000*R₀.H≤R₀.N
    linarith only[hf,h.height]
 exact fun h₀=>(h₀ rfl).elim

theorem fifthScreen(hv:n0ac v P)(h:v.useG=true):
  baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P:=by
 obtain⟨F,d,p,y⟩:=(hv.directions peak_gates).1 h
 exact⟨⟨F,d,p,le_trans (show mZPeak.Y≤billPeak.g.Y by norm_num[mZPeak,billPeak,mgPeak]) y⟩,
  Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZPeak.gain*mZPeak.Y≤billPeak.g.Y by
   norm_num[mZPeak,billPeak,mgPeak]) y⟩⟩

theorem baseSite(hv:n0ac v P)
  (hg:v= .weak→ Weak.Site baseProjection billPeak.g P)
  (hr:(WithGrade R₀ v).g≠0):Weak.Site baseProjection billPeak.g P:=by
 have h:v.useG=true:=by
  by_contra hn
  exact hr (by simp[WithGrade,Entry.g,hn])
 cases v with
 | full=>
  change Iris71.Geo.Classified .full P at hv
  rcases hv with h|⟨F,d,p,hy⟩
  · contradiction
  exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billPeak.g.gain*billPeak.g.Y≤topRate by
   norm_num[billPeak,mgPeak,topRate]) hy⟩
 | weak=>exact hg rfl
 | _=>contradiction

theorem chooseRaw(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(ha:AdmitGrade billPeak P (WithGrade R₀ v))
  (hg:(WithGrade R₀ v).g≠0→ Weak.Site baseProjection billPeak.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P)
  (u:Peak.Classified c (WithGrade R₀ v) z):ChoiceAt c P R₀:=by
 refine⟨v,z,fun he=>(hp he).elim,ha,hg,?_,?_,u⟩
 · intro hz
   obtain⟨he,hs,hzsite⟩:=values hz
   refine⟨hp,he,hs,?_,hzsite⟩
   change 3/100*z≤R₀.N
   have hf:=o.2.2.1
   norm_num[Dual.val,Dual.unit,rat] at hf
   linarith only[he,hf,h.low]
 change z≤2*R₀.H
 by_cases hz:z=0
 · rw[hz];exact mul_nonneg (by norm_num) h.height
 linarith only[h.low,(values hz).1]

theorem chooseFrom(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(hv:n0ac v P)
  (hg:v= .weak→ Weak.Site baseProjection billPeak.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P)
  (u:Peak.Classified c (WithGrade R₀ v) z):ChoiceAt c P R₀:=
 chooseRaw hp o h (admitPeak hv o h) (baseSite hv hg) values u

def ordinaryPanel(c:Peak.Concert):QuotePanel:=
 {c.panel with sheet:={c.core.sheet with book:=fun x=>{c.core.sheet.book x with fee:=0}}}

theorem noAxisCase(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(hv:n0ac v P)(ok:Peak.earlyWell c.panel=true)
  (obs:Observed c.panel (WithGrade R₀ v))
  (it:Item (ordinaryPanel c) (WithGrade R₀ v)):
  ChoiceAt c P R₀:=by
 cases it with
 | free ht=>exact(o.2.1.ne ht).elim
 | small hs=>
  have hn:v≠ .weak:=by
   intro he
   subst v
   cases hs with
   | front hf _=>contradiction
   | back hf _=>contradiction
   | proper hf _=>rcases hf with hf|hf<;>contradiction
  exact chooseFrom hp o h hv (fun he=>(hn he).elim) (fun h=>(h rfl).elim) (Peak.small obs ok hs)
 | @curve k hk=>
  have route:=Peak.profile obs ok hk
  by_cases he:k=10
  · subst k
    have hv':v= .weak:=hk.kind.trans (show face 10= .weak from rfl)
    subst v
    have hg:AdmitGrade billPeak P (WithGrade R₀ .front):=by
     exact⟨fun h=>(h rfl).elim,(admitPeak hv o h).2⟩
    change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
    exact chooseRaw hp o h hg (fun h=>(h rfl).elim)
     (fun _=>⟨rfl,fifthScreen hv rfl⟩) route
  rw[Peak.ordinaryGrade.other he] at route
  have hn:v≠ .weak:=by
   have hk':v=face k:=hk.kind
   rw[hk']
   simp[face,he]
   split_ifs<;>simp
  apply chooseFrom hp o h hv (fun h=>(hn h).elim) _ route
  intro hz
  split at hz
  · next hu=>
     rw[if_pos hu]
     refine⟨rfl,fifthScreen hv ?_⟩
     change (WithGrade R₀ v).family.useG=true
     rw[hk.kind]
     unfold Peak.Uses at hu
     unfold face
     split_ifs<;>first | rfl | omega
  contradiction
 | axis hk hu path charge=>
   have hn:R₀.N≤Dual.val 0:=charge.limit
   have hp:=(mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
   exact(hp.not_ge (hn.trans val_zero.le)).elim
end
section
open Iris71.Certificate.Interval Iris71.Dual
open Live72
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem fullObservation{c:Peak.Concert}{v:Family}{u:Entry}
  (meas:Measured c.panel u)(side:val c.core.sheet.law.tax.s*u.Q≤u.H)
  (caps:n0ad c.panel P u)(hv:n0ao v P):
  Observed c.panel (WithGrade u v):=
 ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
  meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem ordinaryPeak{tab:Layers (value 11168834)}
  (s:Selection N G C (14875/1000) tab 5201012 (bp0::peakLane) i j)
  (q:Regular N C i j g w₀ Γ Δ cut)(u:Ruling.Tuned.Agreement g w₀ Γ h)
  (hl:968≤h)(hu:h≤1211)(hn:264940000000000000=Γ.card)
  (hp:P∈sponsors N C i Δ cut)(hne:P≠ ⊥)(axis:isAxis P=false)
  (o:OpenGroup (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
  (meas:Measured (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
  (live:Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billPeak Δ cut P))
  (caps:n0ad (Peak.venue i).panel P (postedRow N C i billPeak Δ cut P)):
  ChoiceAt (Peak.venue i) P (postedRow N C i billPeak Δ cut P):=by
 let panel:=ordinaryPanel (Peak.venue i)
 have terms:=Peak.all_terms i s.located.row
 have prices:=Peak.specs i s.located.row
 have tune:=terms.tuning hl hu
 obtain⟨v,hv,hb,cert⟩:=live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
 have pay:=Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
 have paid:Service g w₀ Γ N C i j (14875/1000) panel:=⟨pay.lines,pay.face⟩
 have hi:=(Peak.all_ready i s.located.row).high.symm.trans_le terms.upper
 have it:=q.peakItem (p:=panel) (D:=billPeak) (v:=v) s hp hne
  (Sheets.frame terms.frame) tune u hi Dp paid peak_limits live.right cert
 have ctr:=q.control (D:=billPeak) s hp hne terms.frame.2.2.1
 exact noAxisCase hne o meas hv terms.ok (fullObservation meas ctr caps ⟨hv,hb⟩) it

end
end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Iris71.Dual
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
def Last(i:Bin):Prop:=
 let b:=(venue i).core.sheet
 (b.row b.n).C≤1200*unit∧(b.row (closeIndex (venue i).panel)).G≤668*unit

private theorem added{i:Bin}{l:List Bin}
  (h:Last i)(t:∀j∈l,Last j):∀j∈i::l,Last j:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj

theorem last:∀i∈bp0 :: peakLane,Last i:=by
 exact
  added (i:=bp0) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp1) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp2) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp3) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp4) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp5) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp6) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp7) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp8) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp9) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp10) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp11) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp12) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp13) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp14) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp15) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp16) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp17) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp18) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp19) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp20) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp21) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp22) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp23) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp24) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp25) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp26) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp27) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp28) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp29) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp30) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp31) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp32) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp33) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp34) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp35) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp36) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp37) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp38) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp39) (by unfold Last;dsimp only;decide+kernel) <|
  fun _ h=>by simp at h
end Iris71.Certificate.Corridor.Auction.Peak
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
def PeakAxes:Prop:=
 ∀{g w t h m},Ruling.Tuned.Agreement g w t h→264940000000000000=t.card →
  1043≤h→h≤1211→801≤ m→m≤h →
  Catalog.Tight5 g w t h m→Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:Layers (value 11168834)} {i j:Bin},
  Selection N (3*(h+3)*14875) (3*(h+3)*1000) (14875/1000) tab 5201012 (bp0::peakLane) i j →
  (Settlement.mkFrame 11168834 14875 i j).safe (Settlement.peakCost i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*(h+3)*1000) (gateTime j) g w t cut→ ∀P∈sponsors N (3*(h+3)*1000) i (keepOnly N (3*(h+3)*1000) i t cut) cut,P≠ ⊥ →
   let a:=postedRow N (3*(h+3)*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (3*(h+3)*1000) i t cut) cut P
   OpenGroup (Peak.venue i).panel a→isAxis P=true →
   Measured (Peak.venue i).panel a →
   Live72 g w t (fiber (keepOnly N (3*(h+3)*1000) i t cut) (home N (3*(h+3)*1000) i cut) P) h P a →
   n0ad (Peak.venue i).panel P a→ ChoiceAt (Peak.venue i) P a




open Iris71.Certificate.Interval
theorem groups_of_axes(f:PeakAxes):PeakGroups:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits cut chosen P hp hne r o
 let C:=3*(h+3)*1000
 let Δ:=keepOnly N C i t cut
 let pick:=choose N C i billPeak Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
 have keep:=chosen.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨chosen,ht,keep.sub,keep.ok⟩
 have ready:=Peak.all_ready i s.located.row
 have reg:=q.register (14875/1000) pick s.located.gap
 have inv:=q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgPeak
  (by norm_num[mgPeak])
  (by norm_num[Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
  (14875/1000) pick
 have pay:=Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
 have meas:Measured (Peak.venue i).panel r:=q.measured (D:=billPeak) s hn ready.stop ready.high hp pay
 obtain⟨d,ok⟩:=Peak.enrolled i s.located.row
 have tc:=peak_book ok s.located.valid
 have coins:=Peak.expandedPeak s.survey s.located ok.clock
 have caps:n0ad (Peak.venue i).panel P r:=by
  intro v hv hb
  have sH:v= .full→firstProjection.lens.Rebates strongPeak.h {P} id
    (fun J=>(registerRow N C i (14875/1000) Δ cut pick J).H):=by
   intro heq
   have hhigh:=o.2.2.1
   norm_num[Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
   apply q.full_rebate u (by omega) rfl (by norm_num[strongPeak,mHPeak])
    (by norm_num[strongPeak,mHPeak]) strongPeak.hc.volume (14875/1000) pick _ hp
   · change 303/10000*r.H≤r.N
     linarith only[hhigh,meas.height]
   · subst v
     exact hv
  exact reg.tick hp hne s tc coins inv peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
   (fun _=>baseProjection.rebate_free (by norm_num[strongPeak,mGPeak])) sH
   (fun _=> .inr (fun n hn=>of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).2))
   (fun _=>firstProjection.lens.rebate_free (by norm_num[billPeak,mhPeak]))
 have lastCap:r.H≤1460∧r.J≤1460:=by
  have ht':=o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specs i s.located.row).2.1)
  obtain⟨hc,_⟩:=Peak.last i s.located.row
  have v:=caps .base trivial (by simp) _ le_rfl ht'
  have lim:=(Iris71.Dual.val_le.mpr hc).trans
   (show Iris71.Dual.val (1200*Iris71.Dual.unit)≤1460 by
    norm_num[Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
  exact⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
 have live:=q.livePeak s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
 cases he:isAxis P with
 | false=>exact ordinaryPeak s q u (by omega) hu hn hp hne he o meas live caps
 | true=>exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
structure PeakFence(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*degreeG P
 front:E*degreeI P=4*Lines.B*(r.H-r.G/2)
 back:E*degreeJ P=4*Lines.A*(r.J-r.G/2)
 left:r.H≤1200
 right:r.J≤1200
 wide:14875/1000≤E
 full:Iris71.Geo.Classified .full P→ r.G≤668
 first:Iris71.Geo.Classified .front P→ r.H≤640
 second:Iris71.Geo.Classified .back P→ r.J≤640

namespace PeakFence
variable(a:PeakFence r P E)
include a

theorem bound(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  AxisBounds P F∧planeA F≤11000∧planeB F≤2000∧degreeG P≤185:=by
 have ha:=height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
 have hb:=height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
 have hi:0≤degreeI P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
 have hj:0≤degreeJ P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤degreeG P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[Lines.A,Lines.B] at h₁ h₂
 have hl:degreeG P≤185∧degreeI P≤1270∧degreeJ P≤16480:=by
  have he:=a.wide
  have hs:=mul_le_mul_of_nonneg_right he h₀
  have ht:=mul_le_mul_of_nonneg_right he hi
  have hu:=mul_le_mul_of_nonneg_right he hj
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,h₀]
  linarith only[hu,h₂,a.right,hd,hs,h₀]
 have hm:(planeA F:ℚ)≤11000∧(planeA F:ℚ)*degreeG P≤11800*93:=by
  by_cases h:500≤planeA F
  · have hx:(planeA F:ℚ)≤11000∧degreeG P≤93:=by
     have he:=a.wide
     have hs:=mul_le_mul_of_nonneg_right he h₀
     have hu:=mul_le_mul_of_nonneg_right he hj
     have wt:=p.lowerJ a.par.prime a.par.size hv
     have pos:(1:ℚ)≤d:=by exact_mod_cast p.pos
     have raw:=le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F)) pos
     norm_num[θ] at wt
     constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,hg,hj,wt,raw]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(planeA F:ℚ)≤500:=by exact_mod_cast (show planeA F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤planeB F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(planeB F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega

end PeakFence
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{a b v u k i y n x:ℚ}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
structure PeakAxisRoom(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 spare:119/16*v≤y
 price:i≤17/20*(y-119/16*v)
theorem PeakAxisRoom.low(q:PeakAxisRoom v i y):7≤y:=
 by linarith only[q.one,q.spare]
theorem PeakAxisRoom.prod(q:PeakAxisRoom v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-119/8*v),sq_nonneg y]
theorem peak_axis_heavy(q:PeakAxisRoom v i y)(hx:y≤x)
  (h:n*Census.scale≤u*v*Census.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.spare,hx,hv]
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[q.low,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem PeakAxisRoom.medium(q:PeakAxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply peak_axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem PeakAxisRoom.large(q:PeakAxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply peak_axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem peak_axis_rate(hv:1≤v)(ha:v≤87):
  AxisRate (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]

end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.PeakFence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem proper(a:PeakFence r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (pk:n0aC g w t h)(tc:Tuning72 φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*Census.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((Iris71.Geo.Classified .full P∨Iris71.Geo.Classified .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[Lines.B] at hf
 have hg:=a.degree
 have h₀:0≤degreeG P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*degreeG P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:degreeI P≤1171/1000*(r.H-10751/2000*degreeG P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:14875/1000≤E):PeakAxisRoom (degreeG P) (degreeI P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=axis_read_high a.par p hy (by by_cases hf:planeY F=1<;>[exact .inr (hx hf);omega])

 by_cases h:2≤planeY F∨6≤planeX F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':degreeG P≤46:=by
    linarith only[mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
   have hfc:=p.fee_le a.par.size
   have hy':=(Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(planeX F:ℚ)≤degreeG P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
   have hk:(degreeG P+1)/θ≤90∨(degreeG P+1)/θ≤144∧20≤degreeG P∧degreeG P≤46:=by
    rw[θ]
    rcases le_total (degreeG P) 20 with ht|ht
    · left;linarith
    exact Or.inr ⟨by linarith only[hv'],ht,hv'⟩
   have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
   exact .inr ⟨.inl hc,fun _ h=>(room' a.wide).large b.seedB hs h⟩
 have hx':θ*(planeX F:ℚ)≤2:=by
  unfold θ
  linarith only[show(planeX F:ℚ)≤5 by exact_mod_cast (show planeX F≤5 by omega)]
 have hy':(planeY F:ℚ)+1≤2:=by rw[show planeY F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:planeB F≤18
 · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
    (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':degreeG P≤87:=by
  have li:(18:ℚ)≤planeB F:=by exact_mod_cast (show 18≤planeB F by omega)
  linarith only[a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
   mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
 have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (peak_axis_rate b.one hv') hx' hy' (Or.inl hk))
 exact .inr ⟨.inr hc,fun _ h=>(room' a.wide).medium b.seedB hs h⟩
end Iris71.Certificate.Corridor.Section.PeakFence
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem PeakFence.floors(a:PeakFence r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  floorG E (planeX F) (planeY F)≤r.G ∧
  Port.height E (planeX F) (planeY F) (planeB F) Lines.B≤r.H ∧
  Port.height E (planeX F) (planeY F) (planeA F) Lines.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:floorG E (planeX F) (planeY F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(planeB F:ℚ)≤degreeI P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerI a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(planeA F:ℚ)≤degreeJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerJ a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,Lines.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,Lines.A] at hh ⊢
 linarith only[hg,hh]

end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:Decoders}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}

theorem Batch.payPeak(u:Batch c g w t E e)(s:Selection N G C E L f (bp0::peakLane) i j)
  (frame:Sheets.Frame p.sheet.law.phase E)(tune:Tuning72 p.sheet.law.phase h)
  (pk:n0aC g w t h)(ht:i.hi≤8420)(hM:5411000≤M)
  (srv:Service g w t N C i j E p)
  (hc:Edge72.Checks p.sheet.law.tax)(he:0≤e.N)
  (through:∀J∈u.nodes,P≤J)(pl:PlaneLaw P F d)(hy:1≤planeY F)
  (hq:Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤Lines.B*Plane.fee θ (planeX F) (planeY F)):
  p.sheet.law.AxisPaid a e:=by
 apply u.axisPay srv he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.peakPanel s frame tune pk ht hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:Surface J:=(hvalid.resolve_left (by simp)).2
 have cart:=Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
  (u.subset J hj) (u.onCurve J hj)
 have h₀:=π.reads pl.prime (through J hj pl.mem) pl.free hy
 let B:=surfaceSheet J π.size.le (u.fibre J).card
 have hq':=Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
  (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
 unfold Sheets.Card.q at hq'
 unfold Children.samples Children.loss Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
 rw[←mul_div_assoc]
 exact hq'

namespace Peak
private theorem more{i:Bin}{l:List Bin}
  (h:Edge72.Pass 0 (venue i).panel)(t:∀j∈l,Edge72.Pass 0 (venue j).panel):
  ∀j∈i::l,Edge72.Pass 0 (venue j).panel:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj

set_option maxHeartbeats 36000000 in
theorem physical:∀i∈bp0 :: peakLane,Edge72.Pass 0 (venue i).panel:=by
 exact
  more (i:=bp0) Kq <|
  more (i:=bp1) Kq <|
  more (i:=bp2) Kq <|
  more (i:=bp3) Kq <|
  more (i:=bp4) Kq <|
  more (i:=bp5) Kq <|
  more (i:=bp6) Kq <|
  more (i:=bp7) Kq <|
  more (i:=bp8) Kq <|
  more (i:=bp9) Kq <|
  more (i:=bp10) Kq <|
  more (i:=bp11) Kq <|
  more (i:=bp12) Kq <|
  more (i:=bp13) Kq <|
  more (i:=bp14) Kq <|
  more (i:=bp15) Kq <|
  more (i:=bp16) Kq <|
  more (i:=bp17) Kq <|
  more (i:=bp18) Kq <|
  more (i:=bp19) Kq <|
  more (i:=bp20) Kq <|
  more (i:=bp21) Kq <|
  more (i:=bp22) Kq <|
  more (i:=bp23) Kq <|
  more (i:=bp24) Kq <|
  more (i:=bp25) Kq <|
  more (i:=bp26) Kq <|
  more (i:=bp27) Kq <|
  more (i:=bp28) Kq <|
  more (i:=bp29) Kq <|
  more (i:=bp30) Kq <|
  more (i:=bp31) Kq <|
  more (i:=bp32) Kq <|
  more (i:=bp33) Kq <|
  more (i:=bp34) Kq <|
  more (i:=bp35) Kq <|
  more (i:=bp36) Kq <|
  more (i:=bp37) Kq <|
  more (i:=bp38) Kq <|
  more (i:=bp39) Kq <|
  fun _ h=>by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Geo
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
theorem PlaneLaw.peak_z(p:PlaneLaw P F d)
  (ok:2≤planeY F∨1≤planeY F∧4≤planeX F∨11≤planeX F):
  34265/10000≤ intrinsic F:=by
 rw[p.intrinsic_eq,Dual.V]
 have ax:(0:ℚ)≤planeX F:=by positivity
 have ay:(0:ℚ)≤planeY F:=by positivity
 rcases ok with hy | ⟨hy,hx⟩ | hx
 · have y:(2:ℚ)≤planeY F:=by exact_mod_cast hy
   linarith only[ax,y]
 · have y:(1:ℚ)≤planeY F:=by exact_mod_cast hy
   have x:(4:ℚ)≤planeX F:=by exact_mod_cast hx
   linarith only[x,y]
 have x:(11:ℚ)≤planeX F:=by exact_mod_cast hx
 linarith only[x,ay]




end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option synthInstance.maxHeartbeats 180000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
theorem coverage{x y a b:ℕ}(ok:Radial.Site x y a b):
  ∃i<desk0.book.size,(offer i).covers x y a b:=by
 have h:=voted0
 simp only[Panel.ok,Bool.and_eq_true] at h
 obtain⟨i,hi,hc⟩:=Book.cover h.1.1 ok
 exact⟨i,hi,hc⟩

theorem site(pk:n0aC g w t h)(lo:1043≤h)(hi:h≤1211)
  (hs:801≤ m)(hm:m≤h)
  (lf:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C):
  @Sea.Site mode g w t h:=by
 refine⟨pk,by change 968≤h+0;omega,by change h+0≤5526;omega,lo,by change 2*(h+0)≤3*h;omega,?_⟩
 change Atlas71.Lift.HasMixedLift g w t (h+0) (45634+h) (3*h)
 exact lf _ _ (by omega) (by omega) (by omega)

theorem price{j: ℕ}(hj: j < desk0.book.size)
    (st: @Sea.Site mode g w t h)(hi: h≤ 1211)
    (hs: 801≤ m)(p5: Quintic.Catalog.Tight5 g w t h m)(p6: Sextic.Catalog.Price6 g w t h m)
    (sub: Γ ⊆ t)(hon: On g w P Γ)
    (p: PlaneLaw P F 1)(v: InGraph P F H)(lt: TwoLight P)
    (cov: (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0: 0 < planeA F)(ha1: planeA F≤ 11000)(hb0: 0 < planeB F)
    (hn: 0≤ N)(hu: N≤ 265)(hc: N*Census.scale≤ Γ.card)
    (q₄: planeX F= 4→ planeY F= 1 →
       Γ.card≤ 392000*(2130706433*planeB F+30100))
    (q₃: 3≤ planeY F→ 0 < tinyFee (planeX F) (planeY F) →
       Γ.card≤ smallCost 1043 (planeX F) (planeY F) (planeB F)):
    N≤ Dual.val (offer j).rate:= by
  letI: Sea.Mode:= mode
  obtain⟨hx,hy,ha,ha',hb,hb'⟩:= cov
  have byRow: N≤ val (offer j).rate:= by
    have ok:= allN_eq.mp paid j hj
    rw[inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw[splitCheck] at ok
      have complete:= (Bool.and_eq_true_iff.mp ok).2
      let k:= planeB F - (offer j).bl
      have hk: k < (offer j).bh+1-(offer j).bl:= by unfold k;omega
      have eq: (offer j).bl + k= planeB F:= Nat.add_sub_of_le hb
      have payment:= allN_eq.mp complete k hk
      have use (c: (sliceOffer j k).validSea mode.start 1211): N≤ val (offer j).rate:=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _=>q₄ x y) q₃
      simp only[segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only[Sea.verify,Bool.or_eq_true] at ok
    have use (c: (offer j).validSea mode.start 1211): N≤ val (offer j).rate:=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _=>q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain⟨px,py,pr⟩:= of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:= of_decide_eq_true ok
      have c:= p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw[show Quintic.Catalog.tightBand h m= true by
        unfold Quintic.Catalog.tightBand;exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono: Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh:= by
        unfold Quintic.Catalog.charge
        split_ifs<;>omega
      have hr:= (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw[show 100000000000000= 10000000*10000000 by decide,←mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end
section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem round_bound(m:ℕ):m≤(m+9999999)/10000000*10000000:=by
 have a:=Nat.div_add_mod (m+9999999) 10000000
 have b:=Nat.mod_lt (m+9999999) (by decide:0<10000000)
 rw[Nat.mul_comm]
 omega

theorem cash{n k:ℕ}(h:N*Census.scale≤k)(hu:k≤n*10000000):
  N≤Dual.val n:=by
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hu
 norm_num[Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]

theorem cap_price{r:Ticket}(hi:h≤1211)(hs:801≤ m)
  (p5:Quintic.Catalog.Tight5 g w t h m)(p6:Sextic.Catalog.Price6 g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:PlaneLaw P F 1)(v:InGraph P F H)(lt:TwoLight P)
  (cov:r.covers (planeX F) (planeY F) (planeA F) (planeB F))
  (ha0:0<planeA F)(ha1:planeA F≤11000)(hb0:0<planeB F)
  (hc:N*Census.scale≤Γ.card)
  (q₄:planeX F=4→planeY F=1 →
    Γ.card≤392000*(2130706433*planeB F+30100))
  (q₄₂:planeX F=4→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:planeX F=5→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (base:N≤Dual.val r.rate):N≤Dual.val (discount r):=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=cov
 have cheap (n:ℕ) (q:Γ.card≤n*10000000):N≤Dual.val (min r.rate n):=by
  rcases le_total r.rate n with l|l
  · rwa[min_eq_left l]
  rw[min_eq_right l]
  exact cash hc q
 unfold discount
 split
 · rename_i h
   refine cheap _ ?_
   have cost:=q₄ (hx.trans h.1) (hy.trans h.2)
   exact cost.trans ((Nat.mul_le_mul_left 392000
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (round_bound _))
 split
 · rename_i u
   obtain⟨px,py,pb⟩:=u
   have cap:=p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
   rw[show Quintic.Catalog.tightBand h m=true by
     unfold Quintic.Catalog.tightBand;exact decide_eq_true ⟨by omega,hs⟩] at cap
   have mono:Quintic.Catalog.charge true (planeA F) (planeB F)≤Quintic.Catalog.charge true r.ah r.bh:=by
    unfold Quintic.Catalog.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   obtain⟨px,py,pa,pb⟩:=u
   have cap:=p6 sub (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans pb) hon p v lt
   have mono:Sextic.Catalog.charge (planeA F)≤Sextic.Catalog.charge r.ah:=by
    unfold Sextic.Catalog.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
 split
 · rename_i u
   exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
 exact base

theorem to_forest{j:ℕ}(hj:j<desk0.book.size)
  (st: @Sea.Site mode g w t h)(hi:h≤1211)
  (hs:801≤ m)(p5:Quintic.Catalog.Tight5 g w t h m)(p6:Sextic.Catalog.Price6 g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:PlaneLaw P F 1)(v:InGraph P F H)(lt:TwoLight P)
  (cov:(offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
  (ha0:0<planeA F)(ha1:planeA F≤11000)(hb0:0<planeB F)
  (hn:0≤N)(hu:N≤265)(hc:N*Census.scale≤Γ.card)
  (q₄:planeX F=4→planeY F=1 →
    Γ.card≤392000*(2130706433*planeB F+30100))
  (q₄₂:planeX F=4→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:planeX F=5→planeY F=2→ ∀b:ℕ,planeB F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (q₃:3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤ smallCost 1043 (planeX F) (planeY F) (planeB F)):
  CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N:=by
 have paid:=price hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
 apply transport hj cov
 intro r hr he
 exact cap_price hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₄ q₄₂ q₅₂ (he.symm ▸ paid)
end
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem Live72.n3fL(q:Live72 g w t Γ h P r)(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hx:planeX F=4)(hy:planeY F=2)
  (b:ℕ)(hb:planeB F≤b):Γ.card≤100000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.n2rO
 exact Quartz72.Pressure.Tiny.n35M u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.samples

theorem Live72.n3fM(q:Live72 g w t Γ h P r)(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hx:planeX F=5)(hy:planeY F=2)
  (b:ℕ)(hb:planeB F≤b):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.n2rO
 exact Quartz72.Pressure.Tiny.n35N u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.samples
end Iris71.Certificate.Corridor.Section
end
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
def OrdinaryEnd(b:QuotePanel):Prop:=(b.sheet.row b.sheet.n).G≤365*unit
instance (b:QuotePanel):Decidable (OrdinaryEnd b):=by unfold OrdinaryEnd;infer_instance
theorem nextOrdinaryEnd{k:ℕ}{l:List Bin}{i:Bin}
  (h:OrdinaryEnd (venue k i))
  (next:∀j∈l,OrdinaryEnd (venue k j)):
  ∀j∈i::l,OrdinaryEnd (venue k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem ordinaryEndBand0:∀i∈Settlement.lane 0,OrdinaryEnd (venue 0 i):=
 fun _ h=>by simp[Settlement.lane] at h
theorem ordinaryEndBand1:∀i∈Settlement.lane 1,OrdinaryEnd (venue 1 i):=
 nextOrdinaryEnd (i:=b1_0) (show OrdinaryEnd n3gh from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_1) (show OrdinaryEnd n3gr from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_2) (show OrdinaryEnd n3fZ from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_3) (show OrdinaryEnd n3f8 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_4) (show OrdinaryEnd n3gi from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_5) (show OrdinaryEnd n3gs from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_6) (show OrdinaryEnd n3f0 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_7) (show OrdinaryEnd n3f9 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_8) (show OrdinaryEnd n3gj from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_9) (show OrdinaryEnd n3gt from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_10) (show OrdinaryEnd n3f1 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_11) (show OrdinaryEnd n3ga from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_12) (show OrdinaryEnd n3gk from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand2:∀i∈Settlement.lane 2,OrdinaryEnd (venue 2 i):=
 nextOrdinaryEnd (i:=b2_0) (show OrdinaryEnd n3gu from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_1) (show OrdinaryEnd n3f2 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_2) (show OrdinaryEnd n3gb from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_3) (show OrdinaryEnd n3gl from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_4) (show OrdinaryEnd n3gv from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_5) (show OrdinaryEnd n3f3 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_6) (show OrdinaryEnd n3gc from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_7) (show OrdinaryEnd n3gm from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_8) (show OrdinaryEnd n3gw from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_9) (show OrdinaryEnd n3f4 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_10) (show OrdinaryEnd n3gd from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand3:∀i∈Settlement.lane 3,OrdinaryEnd (venue 3 i):=
 nextOrdinaryEnd (i:=b3_0) (show OrdinaryEnd n3gn from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_1) (show OrdinaryEnd n3gx from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_2) (show OrdinaryEnd n3f5 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_3) (show OrdinaryEnd n3ge from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_4) (show OrdinaryEnd n3go from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_5) (show OrdinaryEnd n3fW from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_6) (show OrdinaryEnd n3f6 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_7) (show OrdinaryEnd n3gf from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_8) (show OrdinaryEnd n3gp from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_9) (show OrdinaryEnd n3fX from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_10) (show OrdinaryEnd n3f7 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_11) (show OrdinaryEnd n3gg from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_12) (show OrdinaryEnd n3gq from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand4:∀i∈Settlement.lane 4,OrdinaryEnd (venue 4 i):=
 nextOrdinaryEnd (i:=b4_0) (show OrdinaryEnd n3fY from by decide+kernel) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem ordinaryEndAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  OrdinaryEnd (venue k i):=by
 interval_cases k
 · exact ordinaryEndBand0 i hi
 · exact ordinaryEndBand1 i hi
 · exact ordinaryEndBand2 i hi
 · exact ordinaryEndBand3 i hi
 · exact ordinaryEndBand4 i hi
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Ticket}{d:ℕ}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 9000000
set_option maxRecDepth 38000
abbrev currents:ℕ→ Sea.Mode
 | 0=>rowMode0
 | 1=>rowMode1
 | 2=>rowMode2
 | 3=>rowMode3
 | _=>rowMode4

def finish:ℕ→ℕ
 | 0=>1211
 | 1=>1149
 | 2=>1090
 | 3=>1686
 | _=>5526

def Received(k:ℕ)(j:ℕ):=
 ∃u tilt, @Sea.verify (currents k) (decide (k=0)) ((desk k).book.row j) u tilt (finish k)=true

theorem receipts{k j:ℕ}(hk:k≤4)(hj:j<(desk k).book.size):Received k j:=by
 interval_cases k
 · exact⟨note0 j,decide (cap0_9 j=1),allN_eq.mp paid0 j hj⟩
 · exact⟨note1 j,tilt1 j,allN_eq.mp paid1 j hj⟩
 · exact⟨note2 j,tilt2 j,allN_eq.mp paid2 j hj⟩
 · exact⟨note3 j,decide (cap3_9 j=1),allN_eq.mp paid3 j hj⟩
 · exact⟨note4 j,decide (cap4_9 j=1),allN_eq.mp paid4 j hj⟩

theorem rate_five{a b A B:ℕ}(peak:Bool)(ha:a≤A)(hb:b≤B):
  Quintic.Catalog.charge peak a b≤Quintic.Catalog.charge peak A B:=by
 cases peak<;>unfold Quintic.Catalog.charge<;>split_ifs<;>omega

theorem fee{k j: ℕ}(hk: k≤ 4)(hj: j < (desk k).book.size)
    (site: @Sea.Site (currents k) g w t (h-(currents k).shift))
    (hi: h-(currents k).shift≤ finish k)
    (main: Quintic.Catalog.mainBand h m= decide (k= 0))
    (pr: Quintic.Catalog.Price5 g w t h m)
    (sub: Γ ⊆ t)(hon: On g w P Γ)
    (p: PlaneLaw P F 1)(v: InGraph P F H)(lt: TwoLight P)
    (cov: ((desk k).book.row j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn: 0≤ N)(hu: N≤ 265)(hc: N*Census.scale≤ Γ.card)
    (q₄: planeX F= 4→ planeY F= 1→ planeB F≤ 30 →
       Γ.card≤ 392000*(2130706433*planeB F+30100))
    (q₃: 3≤ planeY F→ 0 < tinyFee (planeX F) (planeY F) →
       Γ.card≤ smallCost (currents k).start (planeX F) (planeY F) (planeB F)):
    N≤ val ((desk k).book.row j).rate:= by
  letI: Sea.Mode:= currents k
  obtain⟨u,tilt,ok⟩:= receipts hk hj
  obtain⟨hx,hy,ha,ha',hb,hb'⟩:= cov
  have use (c: ((desk k).book.row j).validSea (currents k).start (finish k)):
      N≤ val ((desk k).book.row j).rate:=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only[Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:= of_decide_eq_true ok
    have c:= pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw[main] at c
    have hr:= (Nat.mul_le_mul_right 10000000 (rate_five (decide (k= 0)) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw[show 100000000000000= 10000000*10000000 by decide,←mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)

open Atlas71.Physical.Mixed.Numeric

theorem sailing(pk:n0aC g w t h)(hl:1038≤h)(hu:h≤5526)
  (hm:m≤h)(lf:CommonLift g w t h m):
  let k:=Atlas71.Physical.Mixed.Numeric.band h m
  let z:=currents k
  @Sea.Site z g w t (h-z.shift)∧h-z.shift≤finish k ∧
  Quintic.Catalog.mainBand h m=decide (k=0) ∧
  (z.start=1687→((n2hG k:ℚ)/1000)<1595/100):=by
 let k:=Atlas71.Physical.Mixed.Numeric.band h m
 let z:=currents k
 obtain⟨clear,lf⟩:=lf
 have ht:z.shift≤h:=z.small.trans (by omega)
 have hh:=Nat.sub_add_cancel ht
 have a:z.start≤h-z.shift∧h-z.shift≤finish k ∧
   2*h+m≤3*(h-z.shift)∧3*(h-z.shift)≤z.tip+(h-z.shift) ∧
   47284+h≤z.tip+(h-z.shift)+2*m ∧
   Quintic.Catalog.mainBand h m=decide (k=0)∧(z.start=1687→k=4):=by
  have hk:k≤4:=by unfold k Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
  have hw:k=Atlas71.Physical.Mixed.Numeric.band h m:=rfl
  unfold z
  generalize k=n at hk hw ⊢
  unfold Atlas71.Physical.Mixed.Numeric.band at hw
  unfold Quintic.Catalog.mainBand
  interval_cases n
  · change 1171≤h-0∧h-0≤1211∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤45468+(h-0)∧47284+h≤45468+(h-0)+2*m ∧
     decide (h≤1211∧908≤ m)=decide (0=0)∧(1171=1687→0=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1030≤h-62∧h-62≤1149∧2*h+m≤3*(h-62) ∧
     3*(h-62)≤45760+(h-62)∧47284+h≤45760+(h-62)+2*m ∧
     decide (h≤1211∧908≤ m)=decide (1=0)∧(1030=1687→1=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 917≤h-121∧h-121≤1090∧2*h+m≤3*(h-121) ∧
     3*(h-121)≤47405+(h-121)∧47284+h≤47405+(h-121)+2*m ∧
     decide (h≤1211∧908≤ m)=decide (2=0)∧(917=1687→2=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1212≤h-0∧h-0≤1686∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤47284+(h-0)∧47284+h≤47284+(h-0)+2*m ∧
     decide (h≤1211∧908≤ m)=decide (3=0)∧(1212=1687→3=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1687≤h-0∧h-0≤5526∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤47284+(h-0)∧47284+h≤47284+(h-0)+2*m ∧
     decide (h≤1211∧908≤ m)=decide (4=0)∧(1687=1687→4=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
 obtain⟨ha,hb,hc,hd,he,hf,hg⟩:=a
 refine⟨⟨hh.symm ▸ pk,by omega,by omega,ha,by have:=z.small;omega,?_⟩,hb,hf,?_⟩
 · rw[hh]
   exact lf _ _ hc hd he
 intro hs
 change (n2hG k:ℚ)/1000<_
 rw[hg hs]
 norm_num[n2hG]

end Iris71.Certificate.Corridor.Auction.Port
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
section
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
set_option maxHeartbeats 7000000
set_option maxRecDepth 38000
namespace Live72
variable(q:Live72 g w t Γ h P r)
include q

theorem tiny72(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hb:1≤planeB F)
  (hp:0<tinyFee (planeX F) (planeY F)):
  Γ.card≤Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
   (2130706433*planeB F+11010+2000000*planeY F):=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.n2rO
 have hs:Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G):=by
  change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
  rw[l.width,l.slope]
  unfold Quartz72.Pressure.Tiny.Small
  unfold tinyFee at hp
  split at hp<;>omega
 have hc:=Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
  (l.first.trans_le ha) hb l.second.le l.samples
 have he:Quartz72.jetDegree G=planeX F:=l.width
 rw[he,l.slope] at hc
 exact hc

theorem n4bX(p:PlaneLaw P F d)(v:InGraph P F H)(ha:planeA F≤11000)
  (hb:1≤planeB F)(hx:planeX F=4)(hy:planeY F=1):
  Γ.card≤392000*(2130706433*planeB F+30100):=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.n2rO
 exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
  (l.first.trans_le (ha.trans Dp)) (l.second.symm ▸ hb) l.second.le l.samples

theorem more72(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(v:InGraph P F H)
  (a:Fence72 r P E)(ha:planeA F≤11000)(hb:1≤planeB F)
  (hy:planeY F=2):4≤planeX F:=by
 by_contra! hx
 have ht:=p.xy
 have hs:0<tinyFee (planeX F) (planeY F):=by
  rw[hy]
  rcases (show planeX F=2∨planeX F=3 by omega) with H|H<;>rw[H]<;>decide
 have hc:=q.tiny72 p v ha hb hs
 rw[hy] at hc
 have h₀:Γ.card≤14356*(2130706433*planeB F+11010+2000000*2)+1024:=hc
 have he:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
 have hh:=q.high
 norm_num[Settlement.scale,Dual.val,Dual.unit,rat] at he hh
 obtain⟨hg,hb',_⟩:=a.floors hv p
 have hf:2≤Plane.fee θ (planeX F) (planeY F):=
  (show(2:ℚ)≤planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
 have hf':=mul_le_mul_of_nonneg_left hf (show 0≤E by linarith only[a.size])
 have hm:=(Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₁:=mul_le_mul_of_nonneg_right a.size hm
 unfold Port.height floorG at hb'
 norm_num[Plane.a,θ,Lines.B] at hb'
 unfold θ at hf'
 rcases a.wide with hw|hw
 · have h₂:=mul_le_mul_of_nonneg_right hw hm
   linarith only[hh,he,hb',hf',h₂,hw,hm]
 by_cases h:18≤planeB F
 · have h₂:=hw.2.2.2 (p.front (by omega) (.inl ⟨by omega,h⟩))
   linarith only[hh,he,hb',hf',h₁,h₂,a.size]
 have h₂:(planeB F:ℚ)<18:=by exact_mod_cast Nat.lt_of_not_ge h
 linarith only[hh,he,hb',hf',h₁,h₂,a.size,hm]

theorem n0oC(tot:264940000000000000=t.card):0≤r.N∧r.N≤265:=by
 have h₁:=(mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
 have h₂:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
 rw[←tot] at h₂
 norm_num[Settlement.scale] at h₂
 exact⟨h₁,by linarith only[h₂]⟩
end Live72
theorem Fence72.byProbe{k:ℕ}(f:Fence72 r P E)(q:Live72 g w t Γ h P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (cfg:Edge72.Pass k b)(tune:Tuning72 b.sheet.law.phase h):
  Live72.n0aB b P r:=by
 have hc:b.sheet.law.phase.L≤72936:=cfg.1.1.trans Dp
 have hh:=q.degrees.2.2.1
 rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
 · refine⟨.base,trivial,by simp,.small (.front rfl ?_)⟩
   intro x h
   change r.H≤x at h
   have h₁:val 8400*(r.H+35)≤val b.sheet.law.phase.proper*(x+35):=
    mul_le_mul (val_le.mpr cfg.2.1) (by linarith only[h]) (by linarith only[hh]) (val_nn _)
   exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
 have hl (x:ℚ) (h:r.H≤x):
   r.N≤b.sheet.law.phase.curveFee x*r.H:=by
  exact(hb x h).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
 rcases hv with hv|hv
 · exact⟨.full,hv,by simp,.small (.proper (.inr rfl) (fun x _ hx=>hl x hx))⟩
 exact⟨.front,hv,by simp,.small (.proper (.inl rfl) (fun x _ hx=>hl x hx))⟩

theorem Fence72.last{k:ℕ}(cfg:Edge72.Pass k b)(last:Ends72 b)
  (o:OpenGroup b r)(cap:Live72.n0ad b P r)
  (hk:k=4):
  r.H≤207∧r.J≤207∧(Iris71.Geo.Classified .full P→ r.G≤75) ∧
   (Iris71.Geo.Classified .front P→ r.H≤64):=by
 have ht:=o.2.1.le.trans (val_le.mpr last.1)
 obtain⟨hc,hg,hh⟩:=cfg.2.2.2 hk
 have u:=cap .base trivial (by simp) _ le_rfl ht
 have c:=(val_le.mpr hc).trans (show Dual.val (207*unit)≤207 by norm_num[Dual.val,unit,rat])
 refine⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h=> ?_,fun h=> ?_⟩
 · exact(cap .full h (by simp) _ le_rfl ht).1.trans
    ((val_le.mpr hg).trans (by norm_num[Dual.val,unit,rat]))
 exact(cap .front h (by simp) _ le_rfl ht).2.1.trans
  ((val_le.mpr hh).trans (by norm_num[Dual.val,unit,rat]))

theorem Fence72.cutoff(f:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:3≤planeY F)(hs:E<1595/100):planeB F≤120:=by
 by_contra! hb
 have hx:=p.xy
 have h₀:=(f.wide.resolve_left hs.not_ge).2.2.2 (p.front (by omega) (.inl ⟨by omega,by omega⟩))
 have h₁:=(f.floors hv p).2.1
 have h₂:=Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast hx)
 have h₃:=mul_le_mul_of_nonneg_left
  ((show(3:ℚ)≤planeY F by exact_mod_cast hy).trans h₂) (show 0≤E by linarith only[f.size])
 have h₄:=mul_le_mul_of_nonneg_left (show(120:ℚ)<planeB F by exact_mod_cast hb).le
  (show 0≤E by linarith only[f.size])
 unfold Port.height floorG at h₁
 norm_num[Plane.a,θ,Lines.B] at h₁
 unfold θ at h₃
 linarith only[h₀,h₁,h₃,h₄,f.size]
end
section
open Atlas71.Physical.Mixed.Numeric
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{i:Bin}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
theorem Live72.lastGraph (q : Live72 g w t Γ h P r) (hlo : 1038 ≤ h)
    (f : Fence72 r P ((Port.n2hG (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : n0aE (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Live72.n0aB (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.more72 hv p v f ha' hb (by omega)
  obtain ⟨hl,hu⟩ := q.n0oC tot
  apply f.voted hv p hy hx' hb pay
  apply Port.Panel.locate (Port.prices hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  obtain ⟨site,top,main,hs⟩ := Port.sailing q.data hlo q.span.high hm lf
  refine Port.fee hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
    (fun hl hh _ => q.n4bX p v ha' hb hl hh) ?_
  intro hl hf
  unfold smallCost
  rw [min_eq_left (by split
                      next h => exact f.cutoff hv p hl (hs h)
                      exact hb')]
  exact q.tiny72 p v ha' hb hf

theorem Live72.axisRoute(q:Live72 g w t Γ h P r)(hlo:1038≤h)
  (axis:isAxis P=true)
  (f:Fence72 r P ((Port.n2hG (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
  (hk:Atlas71.Physical.Mixed.Numeric.band h m≤4)(hi:i∈Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
  (hm:m≤h)(tot:264940000000000000=t.card)
  (pr:Quintic.Catalog.Price5 g w t h m)(lf:CommonLift g w t h m)
  (pay:n0aE (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
  (tune:Tuning72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i).sheet.law.phase h):
  Live72.n0aB (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r:=by
 obtain⟨hv,F,d,p⟩:=q.plane
 have hc:=q.cuts hv p
 obtain⟨hy,hx⟩:=hc.2.2.2.2.2.1 axis
 have hx₀:planeX F<p7000:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
 · exact f.byProbe q hv p hy hx hn (Edge72.edgeAt hk hi).2 tune
 have he:=p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
 subst d
 exact q.lastGraph hlo f hk hi hm tot pr lf pay hv p hy hx v

end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Dual
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical
set_option maxHeartbeats 11000000
set_option maxRecDepth 40000
theorem axisGrades:n0af:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=n35O h m s.high
 let E:ℚ:=(panel h m).slope/1000
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 obtain⟨hm,c,hc,ready⟩:=bandService h m s.high
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have eq:((Port.n2hG (band h m):ℚ)/1000)=E:=by
  unfold E Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs<;>rfl
 have he:10751/1000≤E:=by
  rw[←eq]
  generalize band h m=k at hk ⊢
  interval_cases k<;>norm_num[Port.n2hG]
 have hw (hn:band h m≠4):1595/100≤E:=by
  rw[←eq]
  generalize band h m=k at hk hn ⊢
  interval_cases k<;>norm_num[Port.n2hG]
  exact(hn rfl).elim
 have loc:=s.sel.located.row
 have hq:=quoted_at hk loc
 have a:=audited hk loc
 have u:=ready i loc
 have cfg:=(Edge72.edgeAt hk loc).2
 have last:=endsAt hk loc
 intro _ _ _ P hp _ hn ho live cap axis
 let r:=postedRow N C i plan.terms Δ cut P
 have lid:=lids last ho cap
 have sharp (hc:Iris71.Geo.Classified .full P):r.G≤365:=by
  have htick:=ho.2.1.le.trans (val_le.mpr last.1)
  have hu:=cap .full hc (by simp) _ le_rfl htick
  exact hu.1.trans ((val_le.mpr (ordinaryEndAt hk loc)).trans
   (by norm_num[Dual.val,Dual.unit,Iris71.Certificate.rat]))
 have f:Fence72 r P E:=by
  refine⟨?_,he,?_,?_,?_,live.left,live.right,?_,sharp,lid.front,lid.back⟩
  · simpa only[axis] using live.parent
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    rfl
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    change E*degreeI P=4*Lines.B*(E*(degreeG P/2+degreeI P/(4*Lines.B))-E*degreeG P/2)
    norm_num[Lines.B];ring
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    change E*degreeJ P=4*Lines.A*(E*(degreeG P/2+degreeJ P/(4*Lines.A))-E*degreeG P/2)
    norm_num[Lines.A];ring
  by_cases hd:band h m=4
  · exact .inr (Fence72.last cfg last ho cap hd)
  exact .inl (hw hd)
 have pay:n0aE (venue (band h m) i) P r:=by
  intro F d p hy b hx hz
  have hi:=(live.n0oC s.count).1
  apply(q.batch (D:=plan.terms) s.sel hp).payPlane s.sel u.1 hc (by have:=s.low;omega) s.high s.data
   ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm cfg.1 hi _ p hy hx hz
  intro J hj
  exact((Finset.mem_filter.mp hj).2:seating N C i J=P) ▸ (seated N C i J).cover
 have hjet:=n2y1 hc
 have hjFrame:=n2y3 hc
 obtain⟨_,_,h₁,h₂,h₃⟩:=u.1
 exact live.axisRoute s.low axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
  ⟨by have:=s.low;omega,s.high,by omega,by omega,by omega⟩

theorem finalShape:n0aG:=shapeByGrades n2Mk axisGrades
end Atlas71.Physical.Mixed.Numeric
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
set_option autoImplicit false
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable{x y a k:ℕ}{N:ℚ}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem coastReach{r:Ticket}{n path:ℕ}
  (h:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) r 14875 &&
   decide (visible (flagsPeak j) r∧n+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
    16 (rootOf 7) path=true)
  (hy:1≤y)(hx:y≤x)(he:x+2*y=n)
  (hl:18≤n)(hu:n≤22)
  (ht:r.x+2*r.y=n)(hr:6≤r.x)(hq:r.y≤y)
  (ha:r.al≤a)(hb:r.bl≤k)(hn:N≤val r.rate):
  CoveredPeak x y a k N:=by
 obtain⟨i,hp,hc⟩:=traverse_ok h
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
 obtain⟨hf,hh⟩:=of_decide_eq_true hh
 have b:=(test.sound hc).1
 refine⟨7,i,by decide,by decide,hp,
  b.relax (by positivity) ?_ ?_ ha hb hn (.inr (.inr ?_)),?_⟩
 · rw[b.cls]
   have hx₀:x≥6:=by omega
   simp only[family,hr,hx₀,or_true,if_true]
 · rw[fee_num,fee_num]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show numeratorF r.x r.y≤numeratorF x y by unfold numeratorF;omega)
 · apply le_trans _ (Nat.cast_le.mpr hh)
   rw[fee_num]
   have hv:numeratorF x y≤(n+1)*28896:=by unfold numeratorF;omega
   have hp:=Nat.cast_le (α:=ℚ) |>.mpr hv
   norm_num[θ]
   push_cast at hp
   linarith only[hp]
 obtain⟨f₁,f₂,f₃,f₄⟩:=hf
 refine⟨fun h=>(f₁ h).trans ha,?_,?_,AxisFloor.mono f₄ (by omega) hb⟩
 · intro h
   have he:=f₂ h
   exact⟨hy,by omega⟩
 · intro h
   have he:=f₃ h
   omega

theorem remote(hy:1≤y)(hx:y≤x)
  (ha:1≤a)(hb:1≤k)(hn:N≤265)
  (hout:¬(x+2*y≤18∧y≤5))(hc:CoastAllowance x y a k N):CoveredPeak x y a k N:=by

 have hf:family x y k=Family.full:=by
  unfold family
  rw[ite_eq_left (by omega:y≥2∨x≥6)]
 by_cases ht18:x+2*y≤18
 · have he:x+2*y=18:=by omega
   have h₀:18=18→y=6:=by omega
   by_cases c12:k≤12
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 16843568534:=by simpa[coastRate,c12] using paid
     exact coastReach (n:=18) (r:=n0J8) n0J9 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c24:k≤24
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 19732736656:=by simpa[coastRate,c12,c24] using paid
     exact coastReach (n:=18) (r:=n0Ka) n0Kb hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 13≤k by omega) hr
   by_cases c32:k≤32
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22845630061:=by simpa[coastRate,c12,c24,c32] using paid
     exact coastReach (n:=18) (r:=n0Kc) n0Kd hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 25≤k by omega) hr
   by_cases c46:k≤46
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23480978125:=by simpa[coastRate,c12,c24,c32,c46] using paid
     exact coastReach (n:=18) (r:=n0Ke) n0Kf hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 33≤k by omega) hr
   by_cases c60:k≤60
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=18) (r:=n0Kg) n0Kh hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 47≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=18) (r:=n0Ki) n0Kj hy hx he
    Dp Dp Dp Dp (show 6≤y by omega)
    (show 1≤a by omega) (show 61≤k by omega) hr
 by_cases ht19:x+2*y≤19
 · have he:x+2*y=19:=by omega
   have h₀:19=18→y=6:=by omega
   by_cases c6:k≤6
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 15941148320:=by simpa[coastRate,c6] using paid
     exact coastReach (n:=19) (r:=n0Kk) n0Kl hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c15:k≤15
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 18630708729:=by simpa[coastRate,c6,c15] using paid
     exact coastReach (n:=19) (r:=n0Km) n0Kn hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 7≤k by omega) hr
   by_cases c30:k≤30
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22995134040:=by simpa[coastRate,c6,c15,c30] using paid
     exact coastReach (n:=19) (r:=n0Ko) n0Kp hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 16≤k by omega) hr
   by_cases c48:k≤48
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 24342933193:=by simpa[coastRate,c6,c15,c30,c48] using paid
     exact coastReach (n:=19) (r:=n0Kq) n0Kr hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 31≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=19) (r:=n0Ks) n0Kt hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 49≤k by omega) hr
 by_cases ht20:x+2*y≤20
 · have he:x+2*y=20:=by omega
   have h₀:20=18→y=6:=by omega
   by_cases c8:k≤8
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 17446158568:=by simpa[coastRate,c8] using paid
     exact coastReach (n:=20) (r:=n0Ku) n0Kv hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c20:k≤20
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22888612940:=by simpa[coastRate,c8,c20] using paid
     exact coastReach (n:=20) (r:=n0Kw) n0Kx hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 9≤k by omega) hr
   by_cases c39:k≤39
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23738996330:=by simpa[coastRate,c8,c20,c39] using paid
     exact coastReach (n:=20) (r:=n0Ky) n0Kz hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 21≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=20) (r:=n0KA) n0KB hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 40≤k by omega) hr
 by_cases ht21:x+2*y≤21
 · have he:x+2*y=21:=by omega
   have h₀:21=18→y=6:=by omega
   by_cases high:9301≤a
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=21) (r:=n0KC) n0KD hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 9301≤a by omega) (show 1≤k by omega) hr
   by_cases c7:k≤7
   · have kp:k≤coastHigh 21:=by change k≤16;omega
     have paid:=hc 21 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 19987837918:=by simpa[coastRate,c7] using paid
     exact coastReach (n:=21) (r:=n0KE) n0KF hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c16:k≤16
   · have kp:k≤coastHigh 21:=by change k≤16;omega
     have paid:=hc 21 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23749074154:=by simpa[coastRate,c7,c16] using paid
     exact coastReach (n:=21) (r:=n0KG) n0KH hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 8≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=21) (r:=n0KI) n0KJ hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 17≤k by omega) hr
 by_cases ht22:x+2*y≤22
 · have he:x+2*y=22:=by omega
   have h₀:22=18→y=6:=by omega
   by_cases high:9301≤a
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=22) (r:=n0KK) n0KL hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 9301≤a by omega) (show 1≤k by omega) hr
   by_cases c6:k≤6
   · have kp:k≤coastHigh 22:=by change k≤12;omega
     have paid:=hc 22 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 20641237595:=by simpa[coastRate,c6] using paid
     exact coastReach (n:=22) (r:=n0KM) n0KN hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c12:k≤12
   · have kp:k≤coastHigh 22:=by change k≤12;omega
     have paid:=hc 22 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23437744047:=by simpa[coastRate,c6,c12] using paid
     exact coastReach (n:=22) (r:=n0KO) n0KP hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 7≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=22) (r:=n0KQ) n0KR hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 13≤k by omega) hr
 by_cases ht23:x+2*y≤23
 · obtain⟨i,hp,hc⟩:=traverse_ok edge23
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(21:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 21 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band23,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤24*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(24*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band23];omega) hb
   simp[visible,band23] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht24:x+2*y≤24
 · obtain⟨i,hp,hc⟩:=traverse_ok edge24
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(22:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 22 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band24,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤25*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(25*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band24];omega) hb
   simp[visible,band24] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht25:x+2*y≤25
 · obtain⟨i,hp,hc⟩:=traverse_ok edge25
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(23:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 23 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band25,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤26*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(26*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band25];omega) hb
   simp[visible,band25] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht26:x+2*y≤26
 · obtain⟨i,hp,hc⟩:=traverse_ok edge26
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(24:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 24 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band26,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤27*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(27*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band26];omega) hb
   simp[visible,band26] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 obtain⟨i,hp,hc⟩:=traverse_ok outside
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
 obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
 have b:=(test.sound hc).1
 refine⟨7,i,by decide,by decide,hp,
  b.relax (by positivity) ?_ ?_ ha hb ?_ (.inl hh),?_⟩
 · rw[hf]
   exact b.cls
 · change Plane.fee θ (↑(25:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
   rw[fee_num,fee_num]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show numeratorF 25 1≤numeratorF x y by unfold numeratorF;omega)
 · exact hn.trans (by norm_num[outsideRow,Iris71.Dual.val,rat,unit])
 have hfloor:AxisFloor (flagsPeak i) x y k:=
  AxisFloor.mono hf₀.2.2.2 (by simp only[outsideRow];omega) hb
 simp[visible,outsideRow] at hf₀
 simp[OpenFlags,hf₀,hfloor]

end Iris71.Certificate.Corridor.Auction.Port.Peak
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
section
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
namespace Live72
variable(q:Live72 g w t Γ h P r)
include q

theorem morePeak(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(v:InGraph P F H)
  (a:PeakFence r P E)(ha:planeA F≤11000)(hb:1≤planeB F)
  (hy:planeY F=2):4≤planeX F:=by
 by_contra! hx
 have ht:=p.xy
 have hs:0<tinyFee (planeX F) (planeY F):=by
  rw[hy]
  rcases (show planeX F=2∨planeX F=3 by omega) with H|H<;>rw[H]<;>decide
 have hc:=q.tiny72 p v ha hb hs
 rw[hy] at hc
 have h₀:Γ.card≤14356*(2130706433*planeB F+11010+2000000*2)+1024:=hc
 have he:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
 have hh:=q.high
 norm_num[Settlement.scale,Dual.val,Dual.unit,rat] at he hh
 obtain⟨hg,hb',_⟩:=a.floors hv p
 have hf:2≤Plane.fee θ (planeX F) (planeY F):=
  (show(2:ℚ)≤planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
 have hf':=mul_le_mul_of_nonneg_left hf (show 0≤E by linarith only[a.size])
 have hm:=(Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₁:=mul_le_mul_of_nonneg_right a.size hm
 unfold Port.height floorG at hb'
 norm_num[Plane.a,θ,Lines.B] at hb'
 unfold θ at hf'
 have hw:=a.wide
 have h₂:=mul_le_mul_of_nonneg_right hw hm
 linarith only[hh,he,hb',hf',h₂,hw,hm]
end Live72
theorem PeakFence.byProbe{k:ℕ}(f:PeakFence r P E)(q:Live72 g w t Γ h P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (cfg:Edge72.Pass k b)(tune:Tuning72 b.sheet.law.phase h):
  ∃v,n0ao v P∧Small b.sheet.law.phase (WithGrade r v):=by
 have hc:b.sheet.law.phase.L≤72936:=cfg.1.1.trans Dp
 have hh:=q.degrees.2.2.1
 rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
 · refine⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
   intro x h
   change r.H≤x at h
   have h₁:val 8400*(r.H+35)≤val b.sheet.law.phase.proper*(x+35):=
    mul_le_mul (val_le.mpr cfg.2.1) (by linarith only[h]) (by linarith only[hh]) (val_nn _)
   exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
 have hl (x:ℚ) (h:r.H≤x):
   r.N≤b.sheet.law.phase.curveFee x*r.H:=by
  exact(hb x h).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
 rcases hv with hv|hv
 · exact⟨.full,⟨hv,by simp⟩,.proper (.inr rfl) (fun x _ hx=>hl x hx)⟩
 exact⟨.front,⟨hv,by simp⟩,.proper (.inl rfl) (fun x _ hx=>hl x hx)⟩

variable{m:ℕ}
theorem Live72.peakGraphRoute(q:Live72 g w t Γ h P r)
  (f:PeakFence r P (14875/1000))
  (hl:1043≤h)(hu:h≤1211)(hs:801≤ m)(hm:m≤h)
  (tot:264940000000000000=t.card)
  (pr:Quintic.Catalog.Tight5 g w t h m)(pr6:Sextic.Catalog.Price6 g w t h m)
  (lf:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F 1)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(v:InGraph P F H):
  Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N:=by
 have lt:TwoLight P:=f.par.light
 obtain⟨ha,hb⟩:=Radial.seed_positive p v lt hy
 obtain⟨_,ha',hb',_⟩:=f.bound hv p hy
 have hx' (ht:planeY F≤2):4≤planeX F:=by
  by_cases h:planeY F=1
  · exact hx h
  exact q.morePeak hv p v f ha' hb (by omega)
 obtain⟨hn,ht⟩:=q.n0oC tot
 by_cases hbr:planeX F+2*planeY F≤18∧planeY F≤5
 · have st:Radial.Site (planeX F) (planeY F) (planeA F) (planeB F):=
    ⟨by have:=p.xy;unfold firstColumn;split<;>omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
   obtain⟨j,hj,cov⟩:=Port.Peak.coverage st
   have site:=Port.Peak.site q.data hl hu hs hm lf
   refine Port.Peak.to_forest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
    (q.n4bX p v ha' hb) (q.n3fL p v ha') (q.n3fM p v ha') ?_
   intro _ hf
   unfold smallCost
   rw[min_eq_left (by rw[if_neg (by decide:¬ 1043=1687)];exact hb')]
   exact q.tiny72 p v ha' hb hf
 exact Port.Peak.remote hy p.xy ha hb ht hbr
  (Port.Peak.coastPrice (Port.Peak.site q.data hl hu hs hm lf) hu
   q.subset q.cover p v lt hy ha ha' hb hn ht q.count)
end
section
open Live72 Iris71.Certificate.Interval
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem peakClosed{c:Peak.Concert}(cfg:Peak.Layout c)(ok:Peak.earlyWell c.panel=true)
  (q:Live72 g w t Γ h P r)
  (f:PeakFence r P (14875/1000))
  (hne:P≠ ⊥)(o:OpenGroup c.panel r)(meas:Measured c.panel r)
  (ctr:val c.core.sheet.law.tax.s*r.Q≤r.H)(caps:n0ad c.panel P r)
  (pay:n0aE c.panel P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F 1)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(v:InGraph P F H)
  (hfloor:((11168834:ℚ)-5469532)/100000000 -
   1489907/88024/((27*planeX F+124*planeY F:ℕ):ℚ)≤r.t)
  (hfloorB:((11168834:ℚ)-5469532)/100000000 -
   1579715/88024/((27*planeX F+124*planeY F+7*planeB F:ℕ):ℚ)≤r.t)
  (chosen:Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N)
  :
  ChoiceAt c P r:=by
 obtain⟨k,i,hk,ht,path,bid,flags⟩:=chosen
 obtain⟨hG,hH,hJ⟩:=f.floors hv p
 have hb:=(Radial.seed_positive p v f.par.light hy).2
 let fam:=Radial.family (planeX F) (planeY F) (planeB F)
 have elig:n0ao fam P:=by
  constructor
  · unfold fam Radial.family
    split
    · exact p.full (by omega)
    split
    · exact⟨F,1,p,hy,by omega,hb⟩
    split
    · exact p.front hy (by omega)
    trivial
  unfold fam Radial.family;split_ifs<;>simp
 have obs:=fullObservation meas ctr caps elig
 have fee:PricedAxis c.core.sheet.law (Peak.boundsPeak i) (WithGrade r fam):=by
  refine⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
   bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
  intro hz
  have u:=bid.paid.resolve_left hz
  exact pay p hy u.1 u.2
 have alert:Peak.Alerts c (WithGrade r fam) i:=by
  constructor
  · intro h j hj ht
    exact(caps .back trivial (fun _=>p.back (flags.1 h)) j hj ht).2.2.1
  · intro h j hj ht
    exact(caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
  · intro _ he
    rw[cfg.direct] at he
    contradiction
  exact flags.2.2.2.valid hy ((val_nn _).trans meas.start) hfloor hfloorB
 have anchor:fam= .weak→ Weak.Site baseProjection billPeak.g P:=by
  intro he
  have hxy:planeX F=5∧planeY F=1:=by
   unfold fam Radial.family at he
   split_ifs at he<;>first | contradiction | omega
  exact Weak.Site.of_graph p v hv hxy.1 hxy.2
 have site:Weak.ZSite baseProjection mZPeak P:=
  Weak.ZSite.from_graph p v hv hy (by norm_num[mZPeak,weakTop])
 exact chooseFrom hne o meas elig.1 anchor (z:=r.G)
  (fun _=>⟨rfl,⟨F,1,p,p.peak_z (by omega)⟩,site⟩) (Peak.axis obs ok cfg hk ht path fee alert)

theorem PeakFence.endpoints{i:Bin}(cfg:Peak.Last i)(last:Ends72 (Peak.venue i).panel)
  (o:OpenGroup (Peak.venue i).panel r)(cap:n0ad (Peak.venue i).panel P r):
  r.H≤1200∧r.J≤1200∧(Iris71.Geo.Classified .full P→ r.G≤668):=by
 have ht:=o.2.1.le.trans (val_le.mpr last.1)
 obtain⟨hc,hg⟩:=cfg
 have u:=cap .base trivial (by simp) _ le_rfl ht
 have c:=(val_le.mpr hc).trans (show Dual.val (1200*unit)≤1200 by norm_num[Dual.val,unit,rat])
 refine⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h=> ?_⟩
 have ht':=o.2.1.le.trans (val_le.mpr last.2.2.1)
 exact(cap .full h (by simp) _ last.2.1 ht').1.trans
  ((val_le.mpr hg).trans (by norm_num[Dual.val,unit,rat]))
end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem peakAxes:PeakAxes:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
 let C:=3*(h+3)*1000
 let Δ:=keepOnly N C i t cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
 have keep:=chosen.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨chosen,ht,keep.sub,keep.ok⟩
 have loc:=s.located.row
 have terms:=Peak.all_terms i loc
 have prices:=Peak.specs i loc
 have cfg:=Peak.physical i loc
 have tune:=terms.tuning (by omega) hu
 have ctr:=q.control (D:=billPeak) s hp hne terms.frame.2.2.1
 have lid:=lids prices.2 o caps
 obtain⟨left,right,full⟩:=PeakFence.endpoints (Peak.last i loc) prices.2 o caps
 have f:PeakFence r P (14875/1000):=by
  refine⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,lid.front,lid.back⟩
  · simpa only[axis] using live.parent
  · simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
    rfl
  · simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
    change 14875/1000*degreeI P=4*Lines.B*(14875/1000*(degreeG P/2+degreeI P/(4*Lines.B))-14875/1000*degreeG P/2)
    norm_num[Lines.B];ring
  simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
  change 14875/1000*degreeJ P=4*Lines.A*(14875/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-14875/1000*degreeG P/2)
  norm_num[Lines.A];ring
 have pay:n0aE (Peak.venue i).panel P r:=by
  intro F d p hy b hx hz
  have hi:=(live.n0oC hn).1
  have high:=(Peak.all_ready i loc).high.symm.trans_le terms.upper
  have srv:=Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  apply(q.batch (D:=billPeak) s hp).payPeak s (Sheets.frame terms.frame) tune u high
   Dp srv cfg.1 hi _ p hy hx hz
  intro J hj
  exact((Finset.mem_filter.mp hj).2:seating N C i J=P) ▸ (seated N C i J).cover
 obtain⟨hv,F,d,p⟩:=live.plane
 have hc:=live.cuts hv p
 obtain⟨hy,hx⟩:=hc.2.2.2.2.2.1 axis
 have hx₀:planeX F<p7000:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
 · obtain⟨v,hv,small⟩:=f.byProbe live hv p hy hx hn cfg tune
   have hn:v≠ .weak:=by
    intro he
    subst v
    cases small with
    | front hf _=>contradiction
    | back hf _=>contradiction
    | proper hf _=>rcases hf with hf|hf<;>contradiction
   exact chooseFrom hne o meas hv.1 (fun h=>(hn h).elim) (z:=0) (fun h=>(h rfl).elim)
    (Peak.small (fullObservation meas ctr caps hv) terms.ok small)
 have he:=p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
 subst d
 have hage:age N (3*(h+3)*1000) P≤r.t:=by
  change age N (3*(h+3)*1000) P≤closeTime i N (3*(h+3)*1000) P
  rw[closeTime,if_neg hne]
  exact le_max_right _ _
 exact peakClosed (Peak.layouts i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
  ((Iris71.Geo.Radial.Sea.axis_single (M:=11168834) s.survey p f.par v hy).trans hage)
  ((Iris71.Geo.Radial.Sea.axis_singleB (M:=11168834) s.survey p f.par v hy).trans hage)
  (live.peakGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
