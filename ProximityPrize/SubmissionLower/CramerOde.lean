import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.Eval.Degree
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
def price:ℕ→ℚ→ℚ
 | 0,_=>0
 | k+1,x=>(83849*x+(129802+x)*price k x)/(45953+x)
theorem price_mono{x y:ℚ}(hx:0≤x)(hy:x≤y){k:ℕ}(hk:k≤2):
  price k x≤price k y:=by
 have h₁:0<45953+x:=by linarith
 have h₂:0<45953+y:=by linarith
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
 linarith only[hx,mul_nonneg (show 0≤129802+x by linarith) hp]
theorem price_high{x:ℚ}(hx:0≤x)(hy:x≤132342){k:ℕ}(hk:k≤3):
  price k x≤300000:=by
 by_cases hk₂:k≤2
 · apply(price_mono hx hy hk₂).trans
   interval_cases k<;>norm_num[price]
 have h₁:0<45953+x:=by linarith
 rw[show k=3 by omega]
 simp only[price,mul_zero,add_zero]
 field_simp
 have hq:=mul_nonneg (show 0≤48453*x+3930477015 by linarith) (sq_nonneg (x-70000))
 linarith only[hx,hq]
def bonus(k j:ℕ):=price k (132342-(j:ℚ))
theorem bonus_mono{k i j:ℕ}(hk:k<3)(hi:i≤j)(hj:j≤132340):
  bonus k j≤bonus k i:=by
 have h₁:(i:ℚ)≤j:=by exact_mod_cast hi
 have h₂:(j:ℚ)≤132340:=by exact_mod_cast hj
 exact price_mono (by linarith) (by linarith) (by omega)
theorem recurrence{k j:ℕ}(hj:j≤132340):
  (262144-(j:ℚ))*bonus k j+83849*(132342-j) =
   (178295-(j:ℚ))*bonus (k+1) j:=by
 have h₂:(j:ℚ)≤132340:=by exact_mod_cast hj
 unfold bonus
 rw[price]
 have h₁:0<45953+(132342-(j:ℚ)):=by linarith
 field_simp
 ring
theorem charge{k j u s:ℕ}(hj:j≤132340)(hu:u≤(132342-j)*s):
  ((262144-j:ℕ):ℚ)*(u+bonus k j*s) ≤
  ((178295-j:ℕ):ℚ)*(u+bonus (k+1) j*s):=by
 rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
 push_cast
 have h:(u:ℚ)≤(132342-j)*s:=by
  have h₀:(u:ℚ)≤((132342-j:ℕ):ℚ)*(s:ℚ):=by exact_mod_cast hu
  rw[Nat.cast_sub (by omega)] at h₀
  exact h₀
 linarith only[h,congrArg (fun z:ℚ=>z*s) (recurrence (k:=k) hj)]
variable{α ι:Type*}{T G:Finset α}{I J:Finset ι}
variable{k j₀ e t:ℕ}{hit:α→ι→ Prop}
def Node(hit:α→ι→ Prop)(I:Finset ι)(e:ℕ):
  ℕ→Finset α→ℕ→ℕ→ Prop
 | 0,T,t,_=>T.card≤t
 | k+1,T,t,j₀=> ∃G:Finset α,G⊆T∧T.card≤G.card+t ∧
   (G.card≤1∨ ∃J:Finset ι,J⊆I∧j₀≤J.card∧J.card≤132340 ∧
    ∀i∈I \ J, ∃u:ℕ,u+T.card≤t+G.card∧u≤(132342-J.card)*e ∧
     Node hit I e k (G.filter fun z=>hit z i) u J.card)
private theorem incidence(hn:I.card=262144)(hJ:J⊆I)
  (hm:∀z∈G,178295≤(I.filter (hit z)).card)
  {c:ℚ}(hc:∀i∈I \ J,((G.filter fun z=>hit z i).card:ℚ)≤c):
  ((178295-J.card:ℕ):ℚ)*G.card≤((262144-J.card:ℕ):ℚ)*c:=by
 have row (z:α) (hz:z∈G):
   178295-J.card≤((I \ J).filter (hit z)).card:=by
  have hinc:I.filter (hit z)⊆((I \ J).filter (hit z)) ∪ J:=by
   intro i hi
   obtain⟨hi,hh⟩:=mem_filter.mp hi
   by_cases h:i∈J
   · exact mem_union_right _ h
   exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,hh⟩)
  have h:=(hm z hz).trans ((card_le_card hinc).trans (card_union_le _ _))
  omega
 have hsum:(178295-J.card)*G.card≤ ∑i∈I \ J,(G.filter fun z=>hit z i).card:=calc
  _= ∑_∈G,(178295-J.card):=by rw[sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈G,((I \ J).filter (hit z)).card:=sum_le_sum row
  _= ∑i∈I \ J,(G.filter fun z=>hit z i).card:=by
   simp only[card_filter]
   rw[sum_comm]
 have he:((178295-J.card:ℕ):ℚ)*G.card ≤
   ∑i∈I \ J,((G.filter fun z=>hit z i).card:ℚ):=by exact_mod_cast hsum
 apply he.trans
 simpa only[sum_const,nsmul_eq_mul,card_sdiff_of_subset hJ,hn] using
  (sum_le_sum hc: ∑i∈I \ J,((G.filter fun z=>hit z i).card:ℚ)≤ ∑_∈I \ J,c)
def limit(k j:ℕ):=if k=3 then (300000:ℚ) else bonus k j
private theorem basic{k j i:ℕ}(hk:k<3)(hj:j≤132340)(hi:i≤j):
  bonus (k+1) j≤limit (k+1) i:=by
 unfold limit
 split
 · have h:(j:ℚ)≤132340:=by exact_mod_cast hj
   exact price_high (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℚ) j)]) (by omega)
 · exact bonus_mono (by omega) hi hj
theorem count(hn:I.card=262144)(he:0<e)
  (hk:k≤3)(hj:j₀≤132340)
  (hm:∀z∈T,178295≤(I.filter (hit z)).card)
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
  · have h:(j₀:ℚ)≤132340:=by exact_mod_cast hj
    have h₁:1≤limit (k+1) j₀:=
     (price_low (by linarith:2≤132342-(j₀:ℚ)) hk').trans (basic hk' hj le_rfl)
    have ht:(T.card:ℚ)≤t+1:=by exact_mod_cast (show T.card≤t+1 by omega)
    linarith only[ht,one_le_mul_of_one_le_of_one_le h₁ he']
  let u:=min (t+G.card-T.card) ((132342-J.card)*e)
  have h₀:u≤(132342-J.card)*e:=min_le_right ..
  have h₁:u+T.card≤t+G.card:=by unfold u;omega
  have h₂ (i:ι) (hi:i∈I \ J):
    ((G.filter fun z=>hit z i).card:ℚ)≤(u:ℚ)+bonus k J.card*e:=by
   obtain⟨v,hv₁,hv₂,hn'⟩:=hnodes i hi
   have hv₃:v≤u:=by unfold u;omega
   have hq:=ih hk'.le hv (fun z hz=>hm z (hG (mem_filter.mp hz).1)) hn'
   rw[limit,if_neg hk'.ne] at hq
   exact hq.trans (add_le_add (by exact_mod_cast hv₃) le_rfl)
  have hs:=incidence hn hJ (fun z hz=>hm z (hG hz)) h₂
  have hp:0<((178295-J.card:ℕ):ℚ):=by exact_mod_cast (show 0<178295-J.card by omega)
  have hv':=le_of_mul_le_mul_left (hs.trans (charge hv h₀)) hp
  have hu':(u:ℚ)+T.card≤(t:ℚ)+G.card:=by exact_mod_cast h₁
  have hh:=mul_le_mul_of_nonneg_right (basic hk' hv hu) (Nat.cast_nonneg (α:=ℚ) e)
  linarith only[hu',hh,hv']
theorem capped(hn:I.card=262144)(he:0<e)(hk:k≤3)
  (hm:∀z∈T,178295≤(I.filter (hit z)).card)
  (ht:t≤132342*e)(h:Node hit I e k T t 0):
  T.card≤432342*e:=by
 have h₁:=count hn he hk (by decide) hm h
 have h₂:limit k 0≤300000:=by
  unfold limit
  split
  · exact le_rfl
  · exact price_high (by norm_num) (by norm_num) hk
 have h₃:(t:ℚ)≤132342*(e:ℚ):=by exact_mod_cast ht
 have h₄:=mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℚ) e)
 have h₅:(T.card:ℚ)≤432342*(e:ℚ):=by linarith only[h₁,h₃,h₄]
 exact_mod_cast h₅
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
variable {α ι : Type*} {T G : Finset α} {I J : Finset ι}
variable {k j₀ e t : ℕ} {hit : α → ι → Prop}
/-- The integer rank function records the original affine equations and the
constant hit rows indexed by the current node. -/
structure Rule (hit : α → ι → Prop) (I : Finset ι) (e D : ℕ)
    (rank : Finset ι → α → ℕ) (U : Finset α) : Prop where
  grow : ∀ S i z, rank S z ≤ rank (insert i S) z ∧ rank (insert i S) z ≤ rank S z + 1
  flat : ∀ S W i z, S ⊆ W → rank (insert i S) z = rank S z →
    rank (insert i W) z = rank W z
  proper : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → rank S z < D
  stable : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → ∀ i ∈ I,
    rank (insert i S) z = rank S z → hit z i
  unique : ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) →
    1 < G.card → S.card ≤ 132340
  minor : ∀ S ⊆ I, S.card ≤ 132341 → ∀ z ∈ U, ∀ B ⊆ U,
    (∀ x ∈ B, rank S x < rank S z) → B.card ≤ (132342-S.card)*e
variable {D : ℕ} {rank : Finset ι → α → ℕ} {U S₀ B : Finset α}
variable {S P : Finset ι}
private theorem rank_eq (h : Rule hit I e D rank U) (z : α)
    (hP : S ⊆ P) (hJ : S ⊆ J)
    (hs : ∀ i ∈ J, rank (insert i S) z = rank S z) :
    rank (P ∪ J) z = rank P z := by
  suffices ∀ A : Finset ι, A ⊆ J → rank (P ∪ A) z = rank P z from this J (Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    intro hA
    rw [union_insert,h.flat S _ a z (hP.trans subset_union_left) (hs a (hA (mem_insert_self _ _)))]
    exact ih ((subset_insert ..).trans hA)
private theorem rank_enlarge (h : Rule hit I e D rank U)
    (hJ : S ⊆ J) (hG : ∀ z ∈ G, ∀ i ∈ J, rank (insert i S) z = rank S z)
    (a : ι) (z : α) (hz : z ∈ G) :
    rank (insert a J) z = rank (insert a S) z := by
  have e := rank_eq h z (subset_insert a S) hJ (hG z hz)
  rwa [insert_union,union_eq_right.mpr hJ] at e
private theorem drop_bound (h : Rule hit I e D rank U) {r : ℕ}
    (hs : S ⊆ I) (hn : S.card ≤ 132341)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z < r) :
    B.card + T.card ≤ (132342-S.card)*e := by
  obtain ⟨z,hz,hr⟩ := hw
  rw [← card_union_of_disjoint hdis]
  apply h.minor S hs hn z hz _ (union_subset hB hT)
  rw [hr]
  intro x hx
  exact (mem_union.mp hx).elim (hrB x) (hrT x)
private theorem assemble (h : Rule hit I e D rank U) (k r : ℕ)
    (hd : r+k = D) (hs : S ⊆ I) (hn : S.card ≤ 132341)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z ≤ r)
    (hh : ∀ z ∈ T, ∀ i ∈ S, hit z i)
    (hp : P ⊆ I)
    (hP : ∀ z ∈ T, ∀ i ∈ P, rank (insert i S) z = rank S z)
    (ht : (132342-S.card)*e ≤ t+B.card) :
    Node hit I e k T t P.card := by
  induction k generalizing r S T B P t with
  | zero =>
    rw [Node]
    have ha := drop_bound h hs hn hw hB hT hdis hrB
      (fun z hz => (h.proper S hs z (hT hz) (hh z hz)).trans_eq (by omega))
    omega
  | succ k ih =>
    let G := T.filter fun z => rank S z = r
    let E := T \ G
    have hGT : G ⊆ T := filter_subset _ _
    have hET : E ⊆ T := sdiff_subset
    have hrG (z : α) (hz : z ∈ G) : rank S z = r := (mem_filter.mp hz).2
    have hrE (z : α) (hz : z ∈ E) : rank S z < r :=
      lt_of_le_of_ne (hrT z (hET hz)) (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hET hz,h⟩))
    have hBE : Disjoint B E := hdis.mono_right hET
    have hbound := drop_bound h hs hn hw hB (hET.trans hT) hBE hrB hrE
    have hcard : T.card = E.card + G.card := (card_sdiff_add_card_eq_card hGT).symm
    have hcost : E.card ≤ t := by omega
    rw [Node]
    refine ⟨G,hGT,by omega,?_⟩
    by_cases hsmall : G.card ≤ 1
    · exact Or.inl hsmall
    let J := I.filter fun i => ∀ z ∈ G, rank (insert i S) z = rank S z
    have hJI : J ⊆ I := filter_subset _ _
    have hPJ : P ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hp hi,fun z hz => hP z (hGT hz) i hi⟩
    have hSJ : S ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hs hi,fun _ _ => by rw [insert_eq_of_mem hi]⟩
    have hflat (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) :
        rank (insert i S) z = rank S z := (mem_filter.mp hi).2 z hz
    have hall (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) : hit z i :=
      h.stable S hs z (hT (hGT hz)) (hh z (hGT hz)) i (hJI hi) (hflat z hz i hi)
    have hJ := h.unique J hJI G (hGT.trans hT) hall (by omega)
    refine Or.inr ⟨J,hJI,card_le_card hPJ,hJ,?_⟩
    intro i hi
    obtain ⟨hiI,hiJ⟩ := mem_sdiff.mp hi
    have hfail : ¬ ∀ z ∈ G, rank (insert i S) z = rank S z :=
      fun he => hiJ (mem_filter.mpr ⟨hiI,he⟩)
    push Not at hfail
    obtain ⟨w,hwG,hwne⟩ := hfail
    have hwU : w ∈ U := hT (hGT hwG)
    have hwr : rank (insert i S) w = r+1 := by
      have := h.grow S i w
      have := hrG w hwG
      omega
    let V := G.filter fun z => hit z i
    have hVG : V ⊆ G := filter_subset _ _
    have hVU : V ⊆ U := (hVG.trans hGT).trans hT
    have hVI (z : α) (hz : z ∈ V) : hit z i := (mem_filter.mp hz).2
    have hnext (z : α) (hz : z ∈ V) : rank (insert i S) z ≤ r+1 :=
      (h.grow S i z).2.trans_eq (by rw [hrG z (hVG hz)])
    have hits (z : α) (hz : z ∈ V) (a : ι) (ha : a ∈ insert i J) : hit z a := by
      rcases mem_insert.mp ha with rfl|ha
      · exact hVI z hz
      exact hall z (hVG hz) a ha
    by_cases fresh : (132342-J.card)*e ≤ t-E.card
    · refine ⟨(132342-J.card)*e,by omega,le_rfl,?_⟩
      have hjcard := card_insert_le i J
      have hlarge := rank_enlarge h hSJ hflat i
      have hmono : J.card ≤ (insert i J).card := card_le_card (subset_insert ..)
      exact ih (B:=∅) (S:=insert i J) (T:=V) (P:=J) (r+1) (by omega)
        (insert_subset hiI hJI) (by omega)
        ⟨w,hwU,(hlarge w hwG).trans hwr⟩ (empty_subset _) hVU (by simp)
        (by simp) (fun z hz => (hlarge z (hVG hz)).trans_le (hnext z hz))
        hits hJI (fun z hz a ha => by rw [insert_eq_of_mem (mem_insert_of_mem ha)])
        (by rw [card_empty,add_zero]; exact Nat.mul_le_mul_right e (by omega))
    refine ⟨t-E.card,by omega,by omega,?_⟩
    have hscard := card_insert_le i S
    have hsmono : S.card ≤ J.card := card_le_card hSJ
    have hnew : Disjoint (B ∪ E) V := by
      rw [disjoint_union_left]
      exact ⟨hdis.mono_right (hVG.trans hGT),Finset.sdiff_disjoint.mono_right hVG⟩
    have hdrop (z : α) (hz : z ∈ B ∪ E) : rank (insert i S) z < r+1 := by
      have he := (mem_union.mp hz).elim (hrB z) (hrE z)
      exact lt_of_le_of_lt (h.grow _ _ _).2 (Nat.succ_lt_succ he)
    have hbnd : (132342-(insert i S).card)*e ≤ t-E.card+(B∪E).card := by
      rw [card_union_of_disjoint hBE]
      have hmono : S.card ≤ (insert i S).card := card_le_card (subset_insert ..)
      exact (Nat.mul_le_mul_right e (show 132342-(insert i S).card ≤ 132342-S.card by omega)).trans
        (by omega)
    exact ih (B:=B∪E) (S:=insert i S) (T:=V) (P:=J) (r+1) (by omega)
      (insert_subset hiI hs) (by omega)
      ⟨w,hwU,hwr⟩ (union_subset hB (hET.trans hT)) hVU hnew hdrop hnext
      (fun z hz a ha => hits z hz a ((insert_subset_insert i hSJ) ha)) hJI
      (fun z hz a ha => h.flat S _ a z (subset_insert ..) (hflat z (hVG hz) a ha))
      hbnd
theorem Rule.card (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178295 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3) :
    U.card ≤ 432342*e := by
  by_cases hz : U = ∅
  · rw [hz,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz,hmax⟩ := exists_max_image U (rank ∅) (nonempty_iff_ne_empty.mpr hz)
  have hp := h.proper ∅ (empty_subset _) z hz (by simp)
  let r := rank ∅ z
  have hk : D-r ≤ 3 := by have := hbase z hz;unfold r;omega
  refine capped hn he hk hm (t:=132342*e) le_rfl ?_
  exact assemble h (S:=∅) (T:=U) (P:=∅) (B:=∅) (D-r) r
    (Nat.add_sub_of_le hp.le) (empty_subset _) (by simp)
    ⟨z,hz,rfl⟩ (empty_subset _) (Subset.refl _) (by simp) (by simp) hmax
    (by simp) (empty_subset _) (by simp) (by simp)
theorem Rule.total (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178295 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + e) :
    T.card ≤ 432343 * e := by
  have hq := h.card hn he hm hbase
  omega
theorem Rule.pay {a b : ℕ} (h : Rule hit I (a+2130706433*b) D rank U)
    (hn : I.card = 262144) (he : 0 < a+2130706433*b)
    (hm : ∀ z ∈ U, 178295 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + (a+2130706433*b)) :
    T.card ≤ 500000*a + 1000000000000000*b := by
  have hq := h.total hn he hm hbase ha
  omega
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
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
   1<G.card→ S.card≤132340)
  (hm:∀S⊆I,S.card≤132341→ ∀z∈U, ∀B⊆U,
   (∀x∈B,rowRank F original hitRow S x<rowRank F original hitRow S z) →
   B.card≤(132342-S.card)*e):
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
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module
abbrev Poly(F:Type*) [Field F]:=Polynomial.degreeLE F (132340:ℕ)
abbrev Aug(F:Type*) [Field F]:=Poly F×F
abbrev Rows(F:Type*) [Field F]:=Module.Dual F (Aug F)
private def polyEquiv(F:Type*)[Field F]:Poly F ≃ₗ[F] (Fin 132341→F):=by
 unfold Poly
 rw[←Polynomial.degreeLT_succ_eq_degreeLE]
 exact Polynomial.degreeLTEquiv F 132341
instance finitePoly (F:Type*) [Field F]:FiniteDimensional F (Poly F):=
 Module.Finite.of_injective (polyEquiv F).toLinearMap (polyEquiv F).injective
theorem poly_dim(F:Type*)[Field F]:Module.finrank F (Poly F)=132341:=by
 rw[(polyEquiv F).finrank_eq,Module.finrank_pi,Fintype.card_fin]
theorem rows_dim(F:Type*)[Field F]:Module.finrank F (Rows F)=132342:=by
 unfold Rows Aug
 rw[Subspace.dual_finrank_eq,Module.finrank_prod,poly_dim,Module.finrank_self]
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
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
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable{F α ι:Type*} [Field F]{U:Finset α}{I:Finset ι}{hit:α→ι→ Prop}
/-- Two distinct labels can share no more hits than the degree of their difference. -/
theorem unique_hits(p:α→ Polynomial F)(pin msg:ι→F)
  (hdeg:∀z∈U,(p z).natDegree≤132340)
  (hdist:Set.InjOn p ↑U)(hpin:Set.InjOn pin ↑I)
  (hpt:∀z∈U, ∀i∈I,hit z i→(p z).eval (pin i)=msg i):
  ∀S⊆I, ∀G⊆U,(∀z∈G, ∀i∈S,hit z i)→1<G.card→ S.card≤132340:=by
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
  Module.Dual F (Polynomial.degreeLE F 132340×F) where
 toFun w:=(w.1.val).eval (pin i)-w.2*msg i
 map_add' w v:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,eval_add,add_mul]
  ring
 map_smul' c w:=by
  simp[eval_smul,mul_sub,mul_assoc]
@[simp] theorem hitRow_apply (pin msg:ι→F) (i:ι)
  (w:Polynomial.degreeLE F 132340×F):
  hitRow pin msg i w=w.1.val.eval (pin i)-w.2*msg i:=rfl
/-- Lagrange interpolants with last coordinate zero separate the hit rows. -/
theorem hitRow_independent(pin msg:ι→F)(S:Finset ι)
  (hpin:Set.InjOn pin ↑S)(hs:S.card≤132341):
  LinearIndependent F (fun i:S=>hitRow pin msg i):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 let q:Polynomial.degreeLE F 132340:=⟨Lagrange.basis S pin i,
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le
   (show(Lagrange.basis S pin i).natDegree≤132340 by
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
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable{F α κ ι:Type*} [Field F]{U:Finset α}{I:Finset ι}{e:ℕ}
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
 · have hdeg (z:α) (_:z∈U):(p z).val.natDegree≤132340:=
    natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
   exact unique_hits (fun z=>(p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h=>h)
 · intro S hs hn z hz B hb hdrop
   have hi:Set.InjOn pin ↑S:=fun _ ha _ hb=>hpin (hs ha) (hs hb)
   have h:=rowRank_minor F original (hitRow pin msg) pt U e hpt hpol S
    (hitRow_independent pin msg S hi hn) z hz B hb hdrop
   rw[rows_dim] at h
   exact h
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module
open scoped Classical
variable{F E:Type*} [Field F][Field E]
private theorem euler_coeff(P:F[X])(n:ℕ):
  (X*P.derivative).coeff n=P.coeff n*(n:F):=by
 cases n with
 | zero=>simp
 | succ n=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
private theorem euler_degree(P:F[X]):
  (X*P.derivative).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n h
 rw[euler_coeff,coeff_eq_zero_of_natDegree_lt h,zero_mul]
private theorem same_degree{p:ℕ} [CharP F p]{P Q:F[X]}
  (hp:P≠0)(hq:Q≠0)(pd:P.natDegree<p)(qd:Q.natDegree<p)
  (wr:P.derivative*Q=P*Q.derivative):
  P.natDegree=Q.natDegree:=by
 have eq:X*P.derivative*Q=P*(X*Q.derivative):=by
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
  (hp:p.natDegree≤132340)(hq:q.natDegree≤132340):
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
  (hd:∀u,(f u).natDegree≤132340)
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
  obtain⟨t,ht⟩:=scalar_of_wedge (p:=2130706433) hu ((hd u).trans_lt (by decide))
   ((hd v.val).trans_lt (by decide)) (sub_eq_zero.mp hw)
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
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module Finset
open scoped Classical
variable{F E α:Type*} [Field F][Field E][Algebra F E]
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
 have hd (u:LinearMap.ker T):(f u).natDegree≤132340:=by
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
 let Q:= ∑i∈range (e+1),C (w (P.coeff i*u))*X^i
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
end Koala29.Cramer
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable{F E α ι:Type*} [Field F][Field E][Algebra F E]
 [CharP F 2130706433]{I:Finset ι}{U:Finset α}{e:ℕ}
theorem ode_card(φ:F[X] →ₐ[F] E)(hφ:Function.Injective φ)
  (A B C D:E[X])(f:α→F[X])(pt:α→F)(pin msg:ι→F)
  (hn:I.card=262144)(hpt:Set.InjOn pt ↑U)(hpin:Set.InjOn pin ↑I)
  (hdist:Set.InjOn f ↑U)(hd:∀z∈U,(f z).natDegree≤132340)
  (he:0<e)(ha:A.natDegree≤e)(hb:B.natDegree≤e)
  (hc:C.natDegree≤e)(hd':D.natDegree≤e)
  (hA:∀z∈U,A.eval (algebraMap F E (pt z))≠0)
  (hode:∀z∈U,
   A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (f z)) +
   B.eval (algebraMap F E (pt z))*φ ((f z).derivative) +
   C.eval (algebraMap F E (pt z))*φ (f z)+D.eval (algebraMap F E (pt z))=0)
  (hm:∀z∈U,178295≤(I.filter fun i=>(f z).eval (pin i)=msg i).card):
  U.card≤432342*e:=by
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
end Koala29.Cramer
end
end
