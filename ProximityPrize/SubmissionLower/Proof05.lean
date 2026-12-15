import ProximityPrize.SubmissionLower.Port79_25
import ProximityPrize.SubmissionLower.Port79_28
import ProximityPrize.SubmissionLower.Port79_41

/-!
Allocation 01, §§8–9. Disjoint fibres for the *whole* early locus, and
separately for a single block root. No choice of a different block at
different marks is needed. The small factors of the high order equation
are counted with multiplicity, unlike the factors of the block root.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace Koala6979.Proof05
noncomputable section

open Finset
open K1_13 (Shape InBox extend)
open Koala6978.Jet4.Subcase2bCore
open scoped Classical

section Fibres

variable {α β:Type*} [DecidableEq α]

/-- Every input is assigned exactly once, including singleton fibres. -/
structure Fibres (Γ:Finset α) (S:Finset β) (hit:α → β → Prop)
    (A:β → Finset α):Prop where
  cover:Γ = S.biUnion A
  disjoint: (S:Set β).PairwiseDisjoint A
  inside: ∀ f ∈ S,A f ⊆ Γ
  on: ∀ f ∈ S,∀ i ∈ A f,hit i f
  count:Γ.card = ∑ f ∈ S,(A f).card

theorem choose_fibres [Nonempty β] (Γ:Finset α) (S:Finset β)
    (hit:α → β → Prop) (h: ∀ i ∈ Γ,∃ f ∈ S,hit i f) :
    ∃ A:β → Finset α,Fibres Γ S hit A:=by
  let pick (i:α):=if hi:i ∈ Γ then Classical.choose (h i hi)
    else Classical.choice (inferInstance:Nonempty β)
  have good (i:α) (hi:i ∈ Γ):pick i ∈ S ∧ hit i (pick i):=by
    dsimp only [pick]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (h i hi)
  let A (f:β):=Γ.filter fun i => pick i = f
  refine ⟨A,⟨?_,?_,fun f _ => filter_subset _ _,?_,?_⟩⟩
  · ext i
    constructor
    · intro hi
      exact mem_biUnion.mpr ⟨pick i,(good i hi).1,mem_filter.mpr ⟨hi,rfl⟩⟩
    · intro hi
      obtain ⟨f,_,hf⟩:=mem_biUnion.mp hi
      exact (mem_filter.mp hf).1
  · intro f _ g _ hfg
    exact disjoint_left.mpr fun i hi hj =>
      hfg ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro f _ i hi
    obtain ⟨hi',eq⟩:=mem_filter.mp hi
    exact eq ▸ (good i hi').2
  · exact card_eq_sum_card_fiberwise (fun i hi => (good i hi).1)

end Fibres

section Factors

open UniqueFactorizationMonoid
variable {F:Type*} [Field F]

abbrev Jet (F:Type*) [Field F]:=Part41.Jets F

theorem box_dvd {f g:Jet F} (hg:g ≠ 0) (hd:f ∣ g) :
    InBox (shape4 f) (shape4 g):=by
  obtain ⟨q,rfl⟩:=hd
  have h:=shape4_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)
  unfold InBox
  omega

theorem box_trans {a b c:Shape} (ha:InBox a b) (hb:InBox b c):InBox a c:=
  ⟨ha.1.trans hb.1,ha.2.1.trans hb.2.1,ha.2.2.trans hb.2.2⟩

theorem sum_shape {α:Type*} (S:Finset α) (v:α → Jet F)
    (hn: ∀ i ∈ S,v i ≠ 0) :
    (shape4 (∏ i ∈ S,v i)).b = (∑ i ∈ S,(shape4 (v i)).b) ∧
    (shape4 (∏ i ∈ S,v i)).j = (∑ i ∈ S,(shape4 (v i)).j) ∧
    (shape4 (∏ i ∈ S,v i)).t = ∑ i ∈ S,(shape4 (v i)).t:=by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,← MvPolynomial.C_1]
    simp only [shape4,MvPolynomial.totalDegree_C,MvPolynomial.weightedTotalDegree_C,
      MvPolynomial.degreeOf_C,sum_empty] <;> exact ⟨True.intro,True.intro,True.intro⟩
  | @insert i S hi ih =>
    have hs: ∀ j ∈ S,v j ≠ 0:=fun j hj => hn j (mem_insert_of_mem hj)
    have hm:=shape4_mul_eq (hn i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hs)
    rw [prod_insert hi,sum_insert hi,sum_insert hi,sum_insert hi,
      hm.1,hm.2.1,hm.2.2,(ih hs).1,(ih hs).2.1,(ih hs).2.2]
    exact ⟨rfl,rfl,rfl⟩

/-- One representative for every associate class, over the original field. -/
structure Radical (Q:Jet F) (S:Finset (Jet F)):Prop where
  ne:Q ≠ 0
  irr: ∀ f ∈ S,Irreducible f
  rel: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g
  dvd: (∏ f ∈ S,f) ∣ Q
  all: ∀ f:Jet F,Irreducible f → f ∣ Q → ∃ g ∈ S,Associated f g

theorem radical_exists {Q:Jet F} (hn:Q ≠ 0) :
    ∃ S:Finset (Jet F),Radical Q S:=by
  let _:StrongNormalizationMonoid (Jet F):=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let M:=normalizedFactors Q
  let S:=M.toFinset
  have hm (f) (hf:f ∈ S):f ∈ M:=Multiset.mem_toFinset.mp hf
  have hi (f) (hf:f ∈ S):Irreducible f:=irreducible_of_normalized_factor f (hm f hf)
  refine ⟨S,hn,hi,?_,(Multiset.toFinset_prod_dvd_prod M).trans
    (prod_normalizedFactors hn).dvd,?_⟩
  · intro f hf g hg hfg
    exact (hi f hf).isRelPrime_iff_not_dvd.mpr fun hd =>
      hfg (normalizedFactors_eq_of_dvd Q f (hm f hf) g (hm g hg) hd)
  · intro f hf hd
    obtain ⟨g,hg,ha⟩:=exists_mem_normalizedFactors_of_dvd hn hf hd
    exact ⟨g,Multiset.mem_toFinset.mpr hg,ha⟩

theorem prime_factor_at {P:Ideal (Jet F)} (hp:P.IsPrime) {Q:Jet F}
    (hn:Q ≠ 0) (hQ:Q ∈ P): ∃ f:Jet F,Irreducible f ∧ f ∣ Q ∧ f ∈ P:=by
  induction Q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem hQ hu)).elim
  | h₃ a p ha hp' ih =>
    rcases hp.mem_or_mem hQ with h | h
    · exact ⟨p,hp'.irreducible,dvd_mul_right _ _,h⟩
    obtain ⟨f,hf,hd,hm⟩:=ih ha h
    exact ⟨f,hf,hd.trans (dvd_mul_left _ _),hm⟩

variable {Q:Jet F} {S:Finset (Jet F)}

theorem Radical.member (h:Radical Q S) {f:Jet F} (hf:f ∈ S):f ∣ Q:=
  (dvd_prod_of_mem (fun x:Jet F => x) hf).trans h.dvd

theorem Radical.meets (h:Radical Q S) {P:Ideal (Jet F)} (hp:P.IsPrime)
    (hQ:Q ∈ P): ∃ g ∈ S,g ∈ P:=by
  obtain ⟨f,hf,hd,hm⟩:=prime_factor_at hp h.ne hQ
  obtain ⟨g,hg,ha⟩:=h.all f hf hd
  exact ⟨g,hg,P.mem_of_dvd ha.dvd hm⟩

theorem Radical.sums (h:Radical Q S) {c:Shape} (hc:InBox (shape4 Q) c) :
    (∑ f ∈ S,(shape4 f).b) ≤ c.b ∧ (∑ f ∈ S,(shape4 f).j) ≤ c.j ∧
    (∑ f ∈ S,(shape4 f).t) ≤ c.t:=by
  have b:=box_trans (box_dvd h.ne h.dvd) hc
  have e:=sum_shape S (fun f => f) (fun f hf => (h.irr f hf).ne_zero)
  unfold InBox at b
  rw [e.1,e.2.1,e.2.2] at b
  exact b

theorem prod_at_prime {P:Ideal (Jet F)} (hp:P.IsPrime) (S:Finset (Jet F))
    (hm: (∏ f ∈ S,f) ∈ P): ∃ f ∈ S,f ∈ P:=by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hm
    exact (hp.ne_top (P.eq_top_of_isUnit_mem hm isUnit_one)).elim
  | @insert f S hf ih =>
    rw [prod_insert hf] at hm
    rcases hp.mem_or_mem hm with h | h
    · exact ⟨f,mem_insert_self _ _,h⟩
    obtain ⟨g,hg,hgP⟩:=ih h
    exact ⟨g,mem_insert_of_mem hg,hgP⟩

end Factors

section Early

variable {F:Type*} [Field F] {U:ℕ → Set (Jet F)}

/-- The sets U may consist just of the bounded generators. -/
def Forced (U:ℕ → Set (Jet F)) (f:Jet F) (d:ℕ):Prop:=
  ∀ r:ℕ,∀ W ∈ U r,f ^ (r-d) ∣ W

theorem Forced.of_dvd {f g:Jet F} {d:ℕ} (h:Forced U f d) (hd:g ∣ f) :
    Forced U g d:=
  fun r W hW => (pow_dvd_pow_of_dvd hd _).trans (h r W hW)

/-- S captures all positive-top equations of delay at most ten, up to
associates. A single layer-320 row suffices to make this a finite choice. -/
structure EarlySet (U:ℕ → Set (Jet F)) (S:Finset (Jet F)):Prop where
  irr: ∀ f ∈ S,Irreducible f
  top: ∀ f ∈ S,0 < (shape4 f).t ∧ (shape4 f).t < K1.p
  rel: ∀ f ∈ S,∀ g ∈ S,f ≠ g → IsRelPrime f g
  powers:Forced U (∏ f ∈ S,f) 10
  all: ∀ f:Jet F,Irreducible f → 0 < (shape4 f).t → Forced U f 10 →
    ∃ g ∈ S,Associated f g

theorem early_set {Q:Jet F} (hn:Q ≠ 0) (hq:Q ∈ U 320)
    (ht: (shape4 Q).t < K1.p) :
    ∃ S,EarlySet U S ∧ (∏ f ∈ S,f)^310 ∣ Q:=by
  obtain ⟨T,hT⟩:=radical_exists hn
  let S:=T.filter fun f => 0 < (shape4 f).t ∧ Forced U f 10
  have sub:S ⊆ T:=filter_subset _ _
  have rel (f) (hf:f ∈ S) (g) (hg:g ∈ S):=hT.rel f (sub hf) g (sub hg)
  have pow:Forced U (∏ f ∈ S,f) 10:=by
    intro r W hW
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro f hf g hg hne
      exact (rel f hf g hg hne).pow_left.pow_right
    · exact fun f hf => (mem_filter.mp hf).2.2 r W hW
  refine ⟨S,⟨fun f hf => hT.irr f (sub hf),?_,rel,pow,?_⟩,pow 320 Q hq⟩
  · intro f hf
    exact ⟨(mem_filter.mp hf).2.1,(box_dvd hn (hT.member (sub hf))).2.2.trans_lt ht⟩
  · intro f hi hpos hd
    have hdiv:f ∣ Q:= (dvd_pow_self f (by decide:320-10 ≠ 0)).trans (hd 320 Q hq)
    obtain ⟨g,hg,ha⟩:=hT.all f hi hdiv
    have hgt:=hpos.trans_le (box_dvd (hT.irr g hg).ne_zero ha.dvd).2.2
    exact ⟨g,mem_filter.mpr ⟨hg,hgt,hd.of_dvd ha.symm.dvd⟩,ha⟩

variable {S:Finset (Jet F)}

theorem EarlySet.forced (hs:EarlySet U S) {f:Jet F} (hf:f ∈ S) :
    Forced U f 10:=hs.powers.of_dvd (dvd_prod_of_mem (fun x => x) hf)

theorem EarlySet.not_forced (hs:EarlySet U S) {P:Ideal (Jet F)}
    (hout: (∏ f ∈ S,f) ∉ P) {g:Jet F} (hi:Irreducible g)
    (ht:0 < (shape4 g).t) (hP:g ∈ P): ¬ Forced U g 10:=by
  intro h
  obtain ⟨f,hf,ha⟩:=hs.all g hi ht h
  exact hout (P.mem_of_dvd (ha.dvd.trans (dvd_prod_of_mem (fun x => x) hf)) hP)

theorem EarlySet.size (hs:EarlySet U S)
    (hb:Part28.DelayBudget S Part41.weight (fun _ => 10)) :
    (∑ f ∈ S,Part41.weight f) ≤ 66 ∧ S.card ≤ 4:=by
  have hw:=Part28.early_weight S Part41.weight (fun _ => 10) hb (fun _ _ => le_rfl)
  have hmin (f:Jet F) (hf:f ∈ S):16 ≤ Part41.weight f:=by
    have hpos:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible (hs.irr f hf)
    have ht:= (hs.top f hf).1
    have hi:3 * (shape4 f).t ≤ (shape4 f).j:=by
      obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup f.support
        (MvPolynomial.support_nonempty.mpr (hs.irr f hf).ne_zero) (fun m => m 3)
      change 3 * f.degreeOf 3 ≤ f.weightedTotalDegree (fun i => i.val)
      rw [MvPolynomial.degreeOf_eq_sup,he]
      refine le_trans ?_ (Finset.le_sup (f:=fun e:Fin 4 →₀ ℕ => Finsupp.weight
        (fun i:Fin 4 => i.val) e) hm)
      rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),
        Fin.sum_univ_four]
      simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
      omega
    unfold Part41.weight
    omega
  have h:S.card * 16 ≤ 66:=by
    calc
      _ = ∑ _f ∈ S,16:=by rw [sum_const,smul_eq_mul]
      _ ≤ _:= (sum_le_sum hmin).trans hw
  exact ⟨hw,by omega⟩

variable {α:Type*} [DecidableEq α]

/-- Exact partition of the unseeded labels. The complement consists of
marks off *every* early factor, not merely off the chosen factor. -/
theorem early_assignment (Γ:Finset α) (M:α → Ideal (Jet F))
    (hp: ∀ i ∈ Γ,(M i).IsPrime) (S:Finset (Jet F)) :
    ∃ A:Jet F → Finset α,∃ L:Finset α,
      Fibres (Γ.filter fun i => (∏ f ∈ S,f) ∈ M i) S (fun i f => f ∈ M i) A ∧
      (∀ i,i ∈ L ↔ i ∈ Γ ∧ (∏ f ∈ S,f) ∉ M i) ∧
      Γ = S.biUnion A ∪ L ∧ Disjoint (S.biUnion A) L ∧
      Γ.card = (∑ f ∈ S,(A f).card) + L.card:=by
  let P (i:α):= (∏ f ∈ S,f) ∈ M i
  let L:=Γ.filter fun i => ¬ P i
  obtain ⟨A,hA⟩:=choose_fibres (Γ.filter P) S (fun i f => f ∈ M i)
    (fun i hi => prod_at_prime (hp i (mem_filter.mp hi).1) S (mem_filter.mp hi).2)
  have he:Γ = S.biUnion A ∪ L:=by
    rw [← hA.cover]
    ext i
    simp only [L,mem_union,mem_filter]
    by_cases h:P i <;> simp [h]
  have hd:Disjoint (S.biUnion A) L:=by
    rw [← hA.cover]
    exact disjoint_left.mpr fun _ hi hl => (mem_filter.mp hl).2 (mem_filter.mp hi).2
  refine ⟨A,L,hA,fun _ => mem_filter,he,hd,?_⟩
  calc
    Γ.card = (S.biUnion A ∪ L).card:=congrArg Finset.card he
    _ = _:=by rw [card_union_of_disjoint hd,← hA.cover,hA.count]

theorem early_payment {Γ:Finset α} {A:Jet F → Finset α}
    {hit:α → Jet F → Prop} (hA:Fibres Γ S hit A)
    (ok:ℕ → ℕ → Prop) (price:ℕ → ℕ → ℕ)
    (hok: ∀ T ⊆ S,ok (∑ f ∈ T,(shape4 f).b) (∑ f ∈ T,(shape4 f).j))
    (hone: ∀ f ∈ S,(A f).card ≤ price (shape4 f).b (shape4 f).j)
    (hsplit: ∀ x y u v,ok x y → ok u v → ok (x+u) (y+v) →
      price x y + price u v ≤ price (x+u) (y+v)) :
    Γ.card ≤ price (∑ f ∈ S,(shape4 f).b) (∑ f ∈ S,(shape4 f).j):=by
  rw [hA.count]
  exact Part28.early_bound S (fun f => (shape4 f).b) (fun f => (shape4 f).j)
    (fun f => (A f).card) ok price hok hone hsplit

end Early

section Blocks

open MvPolynomial
variable {F ι:Type*} [Field F] [DecidableEq ι] (D:Part41.Surfaces F ι)

/-- Forget unused factors, so that every factor kept for a chart has
an actual incidence, even when the input set is empty. -/
structure Block (G:Jet F) (c:Shape) (A:Finset (Jet F))
    (part:Jet F → Finset ι):Prop where
  ne:G ≠ 0
  box:InBox (shape4 G) c
  irr: ∀ f ∈ A,Irreducible f
  dvd: ∀ f ∈ A,f ∣ G
  rel: ∀ f ∈ A,∀ g ∈ A,f ≠ g → IsRelPrime f g
  used: ∀ f ∈ A,∃ i ∈ D.T,f ∈ D.P i
  sums: (∑ f ∈ A,(shape4 f).b) ≤ c.b ∧ (∑ f ∈ A,(shape4 f).j) ≤ c.j ∧
    (∑ f ∈ A,(shape4 f).t) ≤ c.t
  fibres:Fibres D.T A (fun i f => f ∈ D.P i) part

theorem block_assignment {G:Jet F} {c:Shape} (hn:G ≠ 0)
    (hb:InBox (shape4 G) c) (hG: ∀ i ∈ D.T,G ∈ D.P i) :
    ∃ A part,Block D G c A part:=by
  obtain ⟨S,hs⟩:=radical_exists hn
  let A:=S.filter fun f => ∃ i ∈ D.T,f ∈ D.P i
  have sub:A ⊆ S:=filter_subset _ _
  have cover (i:ι) (hi:i ∈ D.T): ∃ f ∈ A,f ∈ D.P i:=by
    obtain ⟨f,hf,hm⟩:=hs.meets (D.prime i hi) (hG i hi)
    exact ⟨f,mem_filter.mpr ⟨hf,i,hi,hm⟩,hm⟩
  obtain ⟨part,hp⟩:=choose_fibres D.T A (fun i f => f ∈ D.P i) cover
  have sums:=hs.sums hb
  exact ⟨A,part,hn,hb,fun f hf => hs.irr f (sub hf),fun _ hf => hs.member (sub hf),
    fun f hf g hg => hs.rel f (sub hf) g (sub hg),fun _ hf => (mem_filter.mp hf).2,
    ⟨(sum_le_sum_of_subset sub).trans sums.1,(sum_le_sum_of_subset sub).trans sums.2.1,
      (sum_le_sum_of_subset sub).trans sums.2.2⟩,hp⟩

theorem full_assignment [CharP F K1.p] [Infinite F] {J:Part41.Columns}
    (hd:Part41.Down J) (hb:Part41.BankColumns J) (hc:J.card = Part41.supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    (hs: ∃ t,Part41.sourceMass - 3*Part41.supportSize ≤
      Part41.prefixMass (Part41.ranks D J) t) :
    ∃ (W G:Jet F),∃ A part,W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
      Part41.OnAll D 475 W ∧ Block D G ⟨135,58,18⟩ A part:=by
  obtain ⟨W,G,hn,hw,ho,hg,hb',hm⟩:=
    Part41.full_equation_and_block D hd hb hc hht hpc hs
  obtain ⟨A,part,hp⟩:=block_assignment D hg hb' hm
  exact ⟨W,G,A,part,hn,hw,ho,hp⟩

theorem divided_assignment [CharP F K1.p]
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {W E:Jet F} (hn:W ≠ 0) (hbox:InBox (shape4 W) Part41.bank)
    (hw:Part41.OnAll D 465 W) (hshape:InBox ⟨2,4,1⟩ (shape4 E))
    (hd:E ^ 465 ∣ W) (he: ∀ i ∈ D.T,E ∉ D.P i) :
    ∃ (R G:Jet F),∃ A part,W = E ^ 465 * R ∧ R ≠ 0 ∧
      InBox (shape4 R) (Part41.residual (shape4 E) 465) ∧
      Part41.OnAll D 465 R ∧ Block D G ⟨134,51,16⟩ A part:=by
  obtain ⟨R,G,hr,hrn,hrb,ho,hg,hgb,hm⟩:=
    Part41.divided_equation_and_block D hht hn hbox hw hshape hd he
  obtain ⟨A,part,hp⟩:=block_assignment D hg hgb hm
  exact ⟨R,G,A,part,hr,hrn,hrb,ho,hp⟩

/-- A lower factor needs a single linear lift through its incident
surfaces, with invertible last partial there. This is the precise
remaining geometric condition in the lower branch of DirectInput. -/
def LinearLift (f:Jet F):Prop:=
  ∃ L:Jet F,(shape4 L).t = 1 ∧ InBox (shape4 L) (Part41.lowerBox (shape4 f)) ∧
    ∀ i ∈ D.T,f ∈ D.P i → L ∈ D.P i ∧ pderiv 3 L ∉ D.P i

def chartOf (f:Jet F):Shape:=
  if (shape4 f).t = 0 then Part41.chart (Part41.lowerBox (shape4 f))
  else Part41.chart (shape4 f)

theorem linear_divisor {L:Jet F} (ht: (shape4 L).t = 1) :
    ∃ g q:Jet F,L = g*q ∧ Irreducible g ∧ (shape4 g).t = 1 ∧ q ∣ pderiv 3 L:=by
  have hn:L ≠ 0:=fun h => by simp [h,shape4] at ht
  have aux (A:Jet F) (ha:A ≠ 0) (hp:0 < (shape4 A).t) :
      ∃ f:Jet F,Irreducible f ∧ 0 < (shape4 f).t ∧ f ∣ A:=by
    induction A using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (ha rfl).elim
    | h₂ u hu =>
      obtain ⟨v,hv⟩:=hu.exists_right_inv
      have h:= (box_dvd (one_ne_zero: (1:Jet F) ≠ 0) (show u ∣ 1 from ⟨v,hv.symm⟩)).2.2
      have hz: (shape4 (1:Jet F)).t = 0:=degreeOf_one 3
      omega
    | h₃ a p h' hp' ih =>
      by_cases h:0 < (shape4 p).t
      · exact ⟨p,hp'.irreducible,h,dvd_mul_right _ _⟩
      have hm:= (shape4_mul_eq hp'.ne_zero h').2.2
      obtain ⟨f,hf,hft,hd⟩:=ih h' (by omega)
      exact ⟨f,hf,hft,hd.trans (dvd_mul_left _ _)⟩
  obtain ⟨g,hg,hgt,q,hq⟩:=aux L hn (by omega)
  have hq0:q ≠ 0:=fun hz => hn (by rw [hq,hz,mul_zero])
  have he:= (shape4_mul_eq hg.ne_zero hq0).2.2
  rw [← hq] at he
  have hz:q.degreeOf 3 = 0:=by
    change (shape4 q).t = 0
    omega
  refine ⟨g,q,hq,hg,by omega,?_⟩
  rw [hq,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hz,mul_zero,add_zero]
  exact dvd_mul_left _ _

theorem block_charts {G:Jet F} {c:Shape} {A:Finset (Jet F)} {part:Jet F → Finset ι}
    (h:Block D G c A part) (hc:c.t < K1.p)
    (hl: ∀ f ∈ A,(shape4 f).t = 0 → LinearLift D f) :
    ∀ f ∈ A,Part41.CommonChart D (part f) (chartOf f):=by
  intro f hf
  unfold chartOf
  split
  · rename_i ht
    obtain ⟨L,htL,hb,hinc⟩:=hl f hf ht
    obtain ⟨g,q,he,hg,htg,hdiv⟩:=linear_divisor htL
    have hn:L ≠ 0:=fun hz => by simp [hz,shape4] at htL
    have hgb:=box_trans (box_dvd hn (show g ∣ L from ⟨q,he⟩)) hb
    refine ⟨le_max_right _ _,le_rfl,le_max_right _ _,g,hg,by omega,?_,
      ⟨hgb.1.trans (le_max_left _ _),hgb.2.1.trans (le_max_left _ _),hgb.2.2⟩,?_⟩
    · rw [htg]
      decide
    · intro i hi
      have hT:=h.fibres.inside f hf hi
      obtain ⟨hm,hs⟩:=hinc i hT (h.fibres.on f hf i hi)
      rw [he] at hm
      exact ((D.prime i hT).mem_or_mem hm).resolve_right
        (fun hq => hs ((D.P i).mem_of_dvd hdiv hq))
  · rename_i ht
    have hp:= (box_trans (box_dvd h.ne (h.dvd f hf)) h.box).2.2.trans_lt hc
    exact ⟨le_max_right _ _,Nat.pos_of_ne_zero ht,le_max_right _ _,f,h.irr f hf,
      Nat.pos_of_ne_zero ht,hp,⟨le_max_left _ _,le_max_left _ _,le_rfl⟩,
      h.fibres.on f hf⟩

end Blocks

section Occurrences

variable {F:Type*} [Field F]

/-- H contains all large powers. Equal small factors may have different
indices. In particular the sum of the small degrees is the true debit. -/
structure SplitAt (m:ℕ) (W H:Jet F) (n:ℕ) (v:ℕ → Jet F):Prop where
  eq:W = H * (∏ i ∈ range n,v i)
  large: ∀ f:Jet F,Irreducible f → f ∣ H → m ≤ Part41.weight f
  small: ∀ i ∈ range n,Irreducible (v i) ∧ Part41.weight (v i) < m

theorem split_at (m:ℕ) {W:Jet F} (hn:W ≠ 0) :
    ∃ H n v,SplitAt m W H n v:=by
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    exact ⟨u,0,fun _ => 1,by simp,fun f hf hd =>
      (hf.not_isUnit (isUnit_of_dvd_unit hd hu)).elim,by simp⟩
  | h₃ a p ha hp ih =>
    obtain ⟨H,n,v,h⟩:=ih ha
    by_cases hbig:m ≤ Part41.weight p
    · refine ⟨p*H,n,v,?_,?_,h.small⟩
      · rw [mul_assoc,← h.eq]
      · intro f hf hd
        rcases hf.prime.dvd_or_dvd hd with hfp | hfH
        · rcases hp.irreducible.dvd_iff.mp hfp with hu | he
          · exact (hf.not_isUnit hu).elim
          have hb:=box_dvd hf.ne_zero he.dvd
          unfold InBox at hb
          unfold Part41.weight at hbig ⊢
          omega
        · exact h.large f hf hfH
    · let v' (i:ℕ):=if i = n then p else v i
      have hprod: (∏ i ∈ range n,v' i) = ∏ i ∈ range n,v i:=by
        apply prod_congr rfl
        intro i hi
        exact if_neg (mem_range.mp hi).ne
      refine ⟨H,n+1,v',?_,h.large,?_⟩
      · rw [prod_range_succ,hprod,show v' n = p by simp [v'],mul_comm p a,
          h.eq,mul_assoc]
      · intro i hi
        by_cases he:i = n
        · rw [he,show v' n = p by simp [v']]
          exact ⟨hp.irreducible,lt_of_not_ge hbig⟩
        · rw [show v' i = v i from if_neg he]
          exact h.small i (mem_range.mpr (by have:=mem_range.mp hi; omega))

theorem SplitAt.debit {m n:ℕ} {W H:Jet F} {v:ℕ → Jet F}
    (h:SplitAt m W H n v) (hn:W ≠ 0) :
    (shape4 W).b = (shape4 H).b + (∑ i ∈ range n,(shape4 (v i)).b) ∧
    (shape4 W).j = (shape4 H).j + (∑ i ∈ range n,(shape4 (v i)).j) ∧
    (shape4 W).t = (shape4 H).t + ∑ i ∈ range n,(shape4 (v i)).t:=by
  have hn' :H * (∏ i ∈ range n,v i) ≠ 0:=h.eq ▸ hn
  have he:=shape4_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')
  have hs:=sum_shape (range n) v (fun i hi => (h.small i hi).1.ne_zero)
  rw [← h.eq,hs.1,hs.2.1,hs.2.2] at he
  exact he

end Occurrences

section Direct

variable {F ι:Type*} [Field F] {U:ℕ → Set (Jet F)} {S:Finset (Jet F)}

theorem below_power {f W:Jet F} {k:ℕ} (h: ¬ f ^ k ∣ W) :
    ∃ a < k,f ^ a ∣ W ∧ ¬ f ^ (a+1) ∣ W:=by
  induction k with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ k ih =>
    by_cases hd:f ^ k ∣ W
    · exact ⟨k,Nat.lt_succ_self _,hd,h⟩
    obtain ⟨a,ha,hf⟩:=ih hd
    exact ⟨a,Nat.lt_succ_of_lt ha,hf⟩

theorem escape {f:Jet F} {d:ℕ} (h: ¬ Forced U f d) :
    ∃ (r a:ℕ) (W:Jet F),W ∈ U r ∧ a+(d+1) ≤ r ∧
      f ^ a ∣ W ∧ ¬ f ^ (a+1) ∣ W:=by
  unfold Forced at h
  push Not at h
  obtain ⟨r,W,hw,hn⟩:=h
  obtain ⟨a,ha,hf⟩:=below_power hn
  exact ⟨r,a,W,hw,by omega,hf⟩

variable (D:Part41.Surfaces F ι)

/-- DirectInput obtained from a failure of divisibility on the actual
generators. In the default case d=10 this failure follows from incidence. -/
theorem direct_of_escape (hs:EarlySet U S)
    (hout: ∀ i ∈ D.T,(∏ f ∈ S,f) ∉ D.P i)
    (hu: ∀ r,∀ W ∈ U r,InBox (shape4 W) Part41.bank ∧ Part41.OnAll D (r-3) W)
    {f:Jet F} (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    {u cost d:ℕ} (hd:10 ≤ d) (hes: ¬ Forced U f d)
    (hprice:u * B_A (Part41.chart (shape4 f)) (Part41.ch (shape4 f))
      (Part41.clip (Part41.residual (shape4 (∏ g ∈ S,g)) (d+1-10))) ≤ (d+1-3)*cost) :
    Part41.DirectInput D u f cost:=by
  by_cases hx: ∀ i ∈ D.T,f ∉ D.P i
  · exact Or.inl hx
  push Not at hx
  obtain ⟨i,hiT,hm⟩:=hx
  obtain ⟨r,a,W,hw,hr,hfa,hnext⟩:=escape hes
  have hrel:IsRelPrime f (∏ g ∈ S,g):=hi.isRelPrime_iff_not_dvd.mpr
    (fun h => hout i hiT ((D.P i).mem_of_dvd h hm))
  exact Or.inr (Or.inr ⟨hi,ht,hp,W,∏ g ∈ S,g,a,d+1,r,by omega,hr,
    (hu r W hw).1,(hu r W hw).2,hfa,hnext,hrel,hout,
    (pow_dvd_pow _ (by omega:d+1-10 ≤ r-10)).trans (hs.powers r W hw),hprice⟩)

theorem direct_eleven (hs:EarlySet U S)
    (hout: ∀ i ∈ D.T,(∏ f ∈ S,f) ∉ D.P i)
    (hu: ∀ r,∀ W ∈ U r,InBox (shape4 W) Part41.bank ∧ Part41.OnAll D (r-3) W)
    {f:Jet F} (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    {u cost:ℕ}
    (hprice:u * B_A (Part41.chart (shape4 f)) (Part41.ch (shape4 f))
      (Part41.clip (Part41.residual (shape4 (∏ g ∈ S,g)) 1)) ≤ 8*cost) :
    Part41.DirectInput D u f cost:=by
  by_cases hx: ∀ i ∈ D.T,f ∉ D.P i
  · exact Or.inl hx
  push Not at hx
  obtain ⟨i,hiT,hm⟩:=hx
  exact direct_of_escape D hs hout hu hi ht hp le_rfl (hs.not_forced (hout i hiT) hi ht hm)
    hprice

/-- Apply Part41 at a *constructed* partition and a multiplicity-preserving
split. These are the two independent factorizations in §9. -/
theorem retained_accounting [CharP F K1.p] [Infinite F] [DecidableEq ι]
    {J:Part41.Columns} (hpair:Part41.MixedPairs D) (ha:Part41.AdditiveOrders D)
    (hd:Part41.Down J) (hb:Part41.BankColumns J) (hcard:J.card = Part41.supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k r:ℕ} (mode:Part41.Mode m u k)
    (hs: ∃ t,Part41.sourceMass - 3*Part41.supportSize ≤
      Part41.prefixMass (Part41.ranks D J) t)
    {W G:Jet F} {c:Shape} (hn:W ≠ 0) (hbox:InBox (shape4 W) Part41.bank)
    (ho:Part41.OnAll D r W) (hg:G ≠ 0) (hgb:InBox (shape4 G) c)
    (hc:c.t < K1.p) (hgm: ∀ i ∈ D.T,G ∈ D.P i)
    (hl: ∀ f:Jet F,Irreducible f → f ∣ G → (∃ i ∈ D.T,f ∈ D.P i) →
      (shape4 f).t = 0 → LinearLift D f)
    (cost:Jet F → ℕ)
    (hsmall: ∀ f:Jet F,Irreducible f → f ∣ W → Part41.weight f < m →
      Part41.DirectInput D u f (cost f)) :
    ∃ A part H n v,Block D G c A part ∧ SplitAt m W H n v ∧
      1920*u*r * (∑ i ∈ D.T,D.w i) ≤
        (∑ f ∈ A,B_A (chartOf f) (Part41.ch (shape4 H)) Part41.bank) +
          ∑ i ∈ range n,cost (v i):=by
  obtain ⟨A,part,ba⟩:=block_assignment D hg hgb hgm
  obtain ⟨H,n,v,sp⟩:=split_at m hn
  have charts:=block_charts D ba hc
    (fun f hf => hl f (ba.irr f hf) (ba.dvd f hf) (ba.used f hf))
  refine ⟨A,part,H,n,v,ba,sp,?_⟩
  rw [sp.eq] at hn hbox ho
  refine Part41.retained_price D hpair ha hd hb hcard hht hpc mode hs
    A part chartOf ba.fibres.cover ba.fibres.disjoint charts H (range n) v
    (fun i => cost (v i)) hn hbox ho sp.large ?_
  intro i hi
  refine hsmall _ (sp.small i hi).1 ?_ (sp.small i hi).2
  rw [sp.eq]
  exact (dvd_prod_of_mem v hi).trans (dvd_mul_left _ _)

end Direct


end
end Koala6979.Proof05
