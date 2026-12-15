import ProximityPrize.SubmissionLower.Solve12Ledger
import ProximityPrize.SubmissionLower.Proof05

/-!
Allocation 01. A retained assignment uses one set of bins from start to finish.
The full and divided strategies split occurrences of the supplied equation,
independently of the chart partition of the vanishing block.
-/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
namespace Koala6979.Solve12
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2b (genToGeo)
open Proof07 (Eligible Packing smallCost debit dot)
open Proof07.Retained (vFull vDiv)
open Part41 (bank ch clip residual)
open scoped Classical BigOperators

variable {z root «X» v:Shape} {m n u p d cap:ℕ}
  {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w} {f W G:Jets}

def Last (b j n:ℕ):Prop:=
  (b = 23 ∧ j = 8 ∧ n = 1339) ∨ (b = 18 ∧ j = 9 ∧ n = 1264) ∨
  (b = 11 ∧ j = 10 ∧ n = 1158) ∨ (b = 12 ∧ j = 10 ∧ n = 1158) ∨
  (b = 4 ∧ j = 11 ∧ n = 1069)

def Schedule (z:Shape) (cap:ℕ):Prop:=
  dot (raiseIndex vFull 315) (clip bank) < 1920*315*495*(cap+1) ∨
  (InBox ⟨2,4,1⟩ z ∧
    dot (raiseIndex vDiv 300) (clip (Part41.residual z 484)) < 1920*300*484*(cap+1)) ∨
  (1 ≤ z.t ∧ ∃ n,Part27.prefixBound z.b z.j n < Part27.mass ∧
    (PrefixTest z (Part27.rootBox z.b z.j n) cap ∨ Last z.b z.j n))

theorem schedule (hz:z.b+5*z.j ≤ 63)
    (ht:3 ≤ z.j → Part28.third z.b z.j ≤ z.t)
    (hr:Route z.b z.j cap):Schedule z cap:=by
  have pos (hj:3 ≤ z.j):1 ≤ z.t:= (le_max_left _ _).trans (ht hj)
  rcases hr with h | ⟨hb,hj,h⟩ | ⟨hj,n,l,tab,h⟩ | ⟨hj,h⟩
  · left
    rw [mul_comm _ (cap+1),← Nat.div_lt_iff_lt_mul (by decide:0 < 1920*315*495)]
    exact Nat.lt_succ_of_le h
  · have h₁:=pos (by omega)
    refine Or.inr (Or.inl ⟨⟨hb,hj,h₁⟩,?_⟩)
    have he:InBox (Part41.residual z 484) (Part41.residual ⟨z.b,z.j,1⟩ 484):=
      ⟨le_refl _,le_refl _,Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h₁) _⟩
    have hc:=clip_mono he
    have hmono (v:Shape):dot v (clip (Part41.residual z 484)) ≤
        dot v (clip (Part41.residual ⟨z.b,z.j,1⟩ 484)):=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left v.b hc.1)
        (Nat.mul_le_mul_left v.j hc.2.1)) (Nat.mul_le_mul_left v.t hc.2.2)
    rw [mul_comm _ (cap+1),← Nat.div_lt_iff_lt_mul (by decide:0 < 1920*300*484)]
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right (hmono _)).trans h)
  · exact Or.inr (Or.inr ⟨pos hj,n,tab.short,
      Or.inl (prefix_test tab rfl rfl (ht hj) hz h)⟩)
  · refine Or.inr (Or.inr ⟨pos hj,?_⟩)
    rcases h with ⟨b,j⟩ | ⟨b,j⟩ | ⟨b,j⟩ | ⟨b,j⟩ | ⟨b,j⟩ <;> rw [b,j]
    · exact ⟨1339,Proof08.exhausted23,Or.inr (by unfold Last; decide)⟩
    · exact ⟨1264,Proof08.exhausted18,Or.inr (by unfold Last; decide)⟩
    · exact ⟨1158,Proof08.exhausted11,Or.inr (by unfold Last; decide)⟩
    · exact ⟨1158,Proof08.exhausted12,Or.inr (by unfold Last; decide)⟩
    · exact ⟨1069,Proof08.exhausted04,Or.inr (by unfold Last; decide)⟩

/-- The retained strategy reserves the original ledger price. The early-fibre
surcharge is accounted for separately in Merge03. -/
def charge (H:Head w):=price (shape4 H.product).b (shape4 H.product).j

theorem head_schedule (H:Head w) :
    Schedule (shape4 H.product) (Part27.combinedBudget - charge H):=
  schedule (head_weight H) (head_third H) (head_route H)

/-- Specialize the row test to the actual remaining number of layers. -/
theorem delay_test (H:Head w) (f:Jets) (ht:0 < (shape4 f).t)
    {e:ℕ} (he:10 < e)
    (h:e ≤ Proof08.certifiedDelay (shape4 f).b (shape4 f).j (ν H.product)) :
    DelayCheck H f e:=by
  have hn:0 < (shape4 f).b + 5*(shape4 f).j:=by
    have:= (Proof07.index_range f).2
    omega
  by_cases eq:e = 11
  · exact Or.inl eq
  right
  unfold Proof08.certifiedDelay at h
  rcases le_max_iff.mp h with hh | hh
  · left
    by_contra! bad
    have fail:Proof08.delay ((shape4 f).b+5*(shape4 f).j) (ν H.product) ≤ e-1:=
      (Proof08.delay_exact hn (head_weight H)).mpr ⟨by omega,bad⟩
    omega
  · right
    have hc:Proof08.corner (shape4 f).b (shape4 f).j ≤ 15:=by
      unfold Proof08.corner
      split_ifs <;> omega
    refine ⟨le_trans (by omega:e-1 ≤ 15) (by decide),?_⟩
    by_contra! bad
    have fail:=Proof08.corner_le (b:= (shape4 f).b) (j:= (shape4 f).j)
      (d:=e-1) (n:=Part21.layers-(e-1)) bad
    omega

theorem delay_cutoff (full:H.Full) (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hn: ¬ f ∣ H.product) :
    Proof08.certifiedDelay (shape4 f).b (shape4 f).j (ν H.product) ≤ delay w f:=by
  have he:10 < Proof08.certifiedDelay (shape4 f).b (shape4 f).j (ν H.product):=by
    unfold Proof08.certifiedDelay Proof08.delay
    exact lt_of_lt_of_le (by decide:10 < 11)
      (le_trans (le_max_left 11 _) (le_max_left _ _))
  rcases delay_test H f ht he le_rfl with h | h | ⟨hl,h⟩
  · rw [h]
    change 10 < delay w f
    exact lt_of_not_ge fun hd => hn (full f hi ht hd)
  · exact H.delay_test hi hn le_rfl h
  · have hd:=delay_box (w:=w) hi.ne_zero ht hl h
    omega

theorem small (D:Proof07.Retained hm) (full:H.Full)
    (avoid: ∀ P ∈ D.T,H.product ∉ P) (hi:Irreducible f) (hp: (shape4 f).b < K1.p)
    (rate:D.meets f → Direct (shape4 H.product) (shape4 f) u n) :
    Small H D.T u f n:=by
  by_cases meet:D.meets f
  · by_cases hz: (shape4 f).t = 0
    · obtain ⟨g,_,ht,hb,hreg⟩:=D.lower_lift hi hz hp meet
      exact Or.inr (Or.inl ⟨hz,⟨g,ht,hb,hreg⟩,(rate meet).1 hz⟩)
    have ht:=Nat.pos_of_ne_zero hz
    obtain ⟨e,he,hcut,hpay⟩:= (rate meet).2 ht
    obtain ⟨P,hP,hf⟩:=meet
    have hd:=delay_cutoff full hi ht (fun dvd => avoid P hP (P.mem_of_dvd dvd hf))
    exact Or.inr (Or.inr ⟨hi,ht,(f.degreeOf_le_totalDegree 3).trans_lt hp,
      e,he,hcut.trans hd,hpay⟩)
  exact Or.inl fun P hP hf => meet ⟨P,hP,hf⟩

private theorem eligible (D:Proof07.Retained hm) (hi:Irreducible f)
    (hb:InBox (shape4 f) «X») (meet:D.meets f):Eligible «X» (shape4 f):=by
  obtain ⟨P,hP,hf⟩:=meet
  obtain ⟨hj,hb'⟩:=D.indices hP hi.ne_zero hf
  exact ⟨hb,hb',hj,(Proof07.index_range f).2,(Proof07.index_range f).1⟩

theorem cut (D:Proof07.Retained hm) (full:H.Full)
    (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (test:PrefixTest (shape4 H.product) root cap):PrefixPrices H D.T root cap:=by
  have fees (f:Jets): ∃ k:ℕ,Irreducible f → Part27.Fits root.b root.j root.t f →
      2 ≤ Part27.wd Part27.idx f →
      Small H D.T 1 f (1920*k+1919) ∧ root.j*k/Part27.wd Part27.idx f ≤ cap:=by
    by_cases h:Irreducible f ∧ Part27.Fits root.b root.j root.t f ∧ D.meets f
    · have hb:=Proof07.fits_shape (s:=root) h.2.1
      obtain ⟨k,hk,hr⟩:=test.2 _ (eligible D h.1 hb h.2.2)
      refine ⟨k,fun _ _ _ => ⟨small D full avoid h.1 (hb.1.trans_lt test.1) (fun _ => hk),?_⟩⟩
      rwa [← (shape_eq f).2.1]
    refine ⟨0,fun hi hf _ => ⟨Or.inl ?_,by simp⟩⟩
    exact fun P hP hm' => h ⟨hi,hf,P,hP,hm'⟩
  exact ⟨fun f => (fees f).choose,fun f => (fees f).choose_spec⟩

/-- The slack between the two coordinates covers either a proportional
debit against the full bank or a unit debit against the residual bank. -/
theorem bill {big:Jets} {a:ℕ → Jets}
    (sp:Proof05.SplitAt m W big n a) (hn:W ≠ 0) (hw:InBox (shape4 W) «X»)
    (gap:p = 13920 ∨ (p = 32160 ∧ «X» = bank)) (v:Shape) :
    dot v (ch (shape4 big)) + (∑ i ∈ range n,smallCost p v (shape4 (a i))) ≤
      dot v (clip «X»):=by
  obtain ⟨hb,hj,ht⟩:=sp.debit hn
  have hb' : (∑ i ∈ range n,debit p (shape4 (a i))) ≤ ∑ i ∈ range n,(shape4 (a i)).b:=
    sum_le_sum fun i _ => (Proof07.debit_bound p (shape4 (a i))).1
  have hj' :13920*(∑ i ∈ range n,debit p (shape4 (a i))) ≤
      p*(∑ i ∈ range n,(shape4 (a i)).j):=by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => (Proof07.debit_bound p (shape4 (a i))).2
  have h₁:max (shape4 big).b (shape4 big).j +
      (∑ i ∈ range n,debit p (shape4 (a i))) ≤ max «X».b «X».j:=by
    unfold InBox at hw
    rcases gap with rfl | ⟨rfl,rfl⟩
    · omega
    · simp only [bank] at hw ⊢
      omega
  have h₂:=hj.ge.trans hw.2.1
  have h₃: (shape4 big).t ≤ min «X».t («X».j/3):=by
    have:= (Proof07.index_range big).2
    have:=hw.2.2
    omega
  have a₁:=Nat.mul_le_mul_left v.b h₁
  have a₂:=Nat.mul_le_mul_left v.j h₂
  have a₃:=Nat.mul_le_mul_left v.t h₃
  rw [mul_add] at a₁ a₂
  simp only [dot,ch,clip,smallCost,sum_add_distrib,← mul_sum]
  omega

private theorem enumerate (A:Finset Jets) :
    ∃ (B:Finset ℕ) (g:ℕ → Jets),Set.InjOn g (B:Set ℕ) ∧ B.image g = A:=by
  let N:=Fintype.card ↥A
  let E:Fin N ≃ ↥A:= (Fintype.equivFin ↥A).symm
  let g:ℕ → Jets:=fun i => if hi:i < N then (E ⟨i,hi⟩).val else 0
  have eg (i:ℕ) (hi:i < N):g i = (E ⟨i,hi⟩).val:=dif_pos hi
  refine ⟨range N,g,?_,?_⟩
  · intro i hi j hj he
    rw [eg i (mem_range.mp hi),eg j (mem_range.mp hj)] at he
    exact congrArg Fin.val (E.injective (Subtype.ext he))
  · ext f
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      rw [eg i (mem_range.mp hi)]
      exact (E _).property
    · intro hf
      obtain ⟨i,hi⟩:=E.surjective ⟨f,hf⟩
      exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,(eg _ i.isLt).trans
        (congrArg Subtype.val hi)⟩

theorem prices (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (pack:Packing root v)
    (rate: ∀ x,Eligible bank x → x.b+5*x.j < m →
      Direct (shape4 H.product) x u (smallCost p v x))
    (budget:dot v (clip «X») < 1920*u*d*(cap+1))
    (gap:p = 13920 ∨ (p = 32160 ∧ «X» = bank)) (hx:InBox «X» bank)
    (hp:root.b < K1.p) (ht:root.t < K1.p)
    (hn:W ≠ 0) (hw:InBox (shape4 W) «X»)
    (hg:G ≠ 0) (hg' :InBox (shape4 G) root) (hon: ∀ P ∈ D.T,G ∈ P) :
    Prices H branches (fun P => (D.bin P).card) m u d cap W:=by
  obtain ⟨big,k,a,sp⟩:=Proof05.split_at m hn
  obtain ⟨A,part,hfit,hcover,hdis,hchart⟩:=D.charts hg hg' hp ht hon
  obtain ⟨B,g,inj,im⟩:=enumerate A
  have mem (i) (hi:i ∈ B):g i ∈ A:=by rw [← im]; exact mem_image_of_mem g hi
  refine ⟨B,fun i => part (g i),fun i => Proof07.coverChart root (shape4 (g i)),
    big,range k,a,fun i => smallCost p v (shape4 (a i)),?_,?_,
    fun i hi => hchart _ (mem i hi),sp.eq,sp.large,?_,?_⟩
  · rw [hcover,← im]
    ext P
    simp only [mem_biUnion,mem_image]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨i,hi,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,h⟩
  · intro i hi j hj hne
    exact hdis (mem i hi) (mem j hj) (fun eq => hne (inj hi hj eq))
  · intro i hi
    have hd:a i ∣ W:=by
      rw [sp.eq]
      exact (dvd_prod_of_mem a hi).trans (dvd_mul_left _ _)
    have hb:=Proof05.box_trans (Proof05.box_trans (Proof05.box_dvd hn hd) hw) hx
    obtain ⟨hir,hlt⟩:=sp.small i hi
    exact small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
      (fun h => rate _ (eligible D hir hb h) hlt)
  · have hs:=Proof07.packing_sum A shape4 hfit pack (ch (shape4 big))
      ⟨le_max_right _ _,(Proof07.index_range big).2⟩
    rw [← im,sum_image inj] at hs
    exact ((Nat.add_le_add_right hs _).trans (bill sp hn hw gap v)).trans_lt budget

theorem strategy_at (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    ∀ cap,Part27.combinedBudget - charge H ≤ cap →
      Strategy H branches (fun P => (D.bin P).card) cap:=by
  intro cap hc
  have hr:Route (shape4 H.product).b (shape4 H.product).j cap:=by
    rcases head_route H with h | ⟨b,j,h⟩ | ⟨j,n,l,t,h⟩ | h
    · exact Or.inl (h.trans hc)
    · exact Or.inr (Or.inl ⟨b,j,h.trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,n,l,t,h.trans hc⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases schedule (head_weight H) (head_third H) hr with h | ⟨hb,h⟩ | ⟨ht,k,hk,route⟩
  · left
    intro W G hn hw _ hg hg' hon
    exact prices D full branches avoid (raise_pack full_pack 315)
      (fun _ => full_item (head_weight H)) h (Or.inr ⟨rfl,rfl⟩)
      ⟨le_refl _,le_refl _,le_refl _⟩ (by decide) (by decide) hn hw hg hg' hon
  · refine Or.inr (Or.inl ⟨hb,?_⟩)
    intro W G hn hw _ hg hg' hon
    exact prices D full branches avoid (raise_pack divided_pack 300)
      (fun _ => divided_item (head_weight H) hb) h (Or.inl rfl)
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩ (by decide) (by decide) hn hw hg hg' hon
  · refine Or.inr (Or.inr ⟨ht,D.free,k,hk,?_⟩)
    rcases route with test | endpt
    · exact Or.inl (cut D full avoid test)
    by_cases newcase : (shape4 H.product).b = 4 ∧ (shape4 H.product).j = 11 ∧ k = 1069
    · have he : D.T = ∅ := by
        have hs:=shape_eq H.product
        rw [hs.2.2] at ht
        rw [hs.1,hs.2.1] at hk newcase
        let L:=prefixLayers H.early H.ne ht branches avoid
        apply L.no_retention hk _ D.free
        unfold Head.product at newcase
        rw [newcase.1,newcase.2.1,newcase.2.2]
        decide
      left
      refine ⟨fun _ => 0, fun f _ _ _ => ⟨Or.inl ?_,by simp⟩⟩
      intro P hP
      rw [he] at hP
      exact False.elim (Finset.notMem_empty P hP)
    · right
      unfold Last at endpt
      dsimp only
      tauto

theorem strategy (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    Strategy H branches (fun P => (D.bin P).card) (Part27.combinedBudget - charge H):=
  strategy_at D full branches avoid _ le_rfl

theorem accounting (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    charge H + D.paid.card ≤ 251220020465988654:=by
  have hs:= (strategy D full branches avoid).bound avoid D.mixed
  have hf:charge H ≤ Part27.combinedBudget:=head_fee H
  rw [D.paid_card]
  change charge H + _ ≤ Part27.combinedBudget
  exact (Nat.add_le_add (Nat.le_refl (charge H)) hs).trans (Nat.add_sub_of_le hf).le

variable {R:Row 4} {S:Finset Jets}

/-- An open incidence on the extension of a fixed native prime.
Only marks in the assembled groups will need this witness. -/
def AtPrime (s:Messages) (a:K) (P:Surface):Prop:=
  (P.map Part25.base).IsPrime ∧ (P.map Part25.base).height = 2 ∧
    (P.map Part25.base).comap genToGeo = P ∧
    Proof07.Incident (P.map Part25.base) (extend (s a))

theorem retained_strategy (msg:Part19.Messages6979 w Γ s) (full:H.Full)
    (T:Finset Surface) (A:Surface → Finset K)
    (groups: ∀ P ∈ T,2 ≤ (A P).card ∧ A P ⊆ Γ ∧ ∀ a ∈ A P,AtPrime s a P)
    (dis: ∀ P Q,P ≠ Q → Disjoint (A P) (A Q))
    (hb: ∀ P ∈ T,Branch w P) (avoid: ∀ P ∈ T,H.product ∉ P)
    {fee:ℕ} (hf:fee ≤ charge H) :
    Part41.MixedPairs (data (fun P => (A P).card) hb) ∧
      Strategy H hb (fun P => (A P).card) (Part27.combinedBudget - fee):=by
  have many (P) (hP:P ∈ T):= (groups P hP).1
  have nonempty (P) (hP:P ∈ T): (A P).Nonempty:=
    card_pos.mp ((by decide:0 < 2).trans_le (many P hP))
  let D:Proof07.Retained msg:= {
    T:=T
    bin:=A
    «over» :=fun P => P.map Part25.base
    many:=many
    disj:=dis
    back:=by
      intro P hP
      obtain ⟨a,ha⟩:=nonempty P hP
      exact ((groups P hP).2.2 a ha).2.2.1
    good:=by
      intro P hP
      refine Classical.choice ?_
      obtain ⟨a,ha⟩:=nonempty P hP
      obtain ⟨hp,ht,_,_⟩:= (groups P hP).2.2 a ha
      exact Proof07.common_surface msg hp ht (groups P hP).2.1
        (nonempty P hP) (fun b hb' => ((groups P hP).2.2 b hb').2.2.2) }
  exact ⟨D.mixed,strategy_at D full hb avoid _ (Nat.sub_le_sub_left hf _)⟩

/-- It is enough to control the actual head fee. There is no requirement
on the price function away from the realized head. -/
theorem payable (msg:Part19.Messages6979 w Γ s) (full:H.Full)
    (L:LocalPayments Γ s H S) (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (hf:L.price (shape4 H.product).b (shape4 H.product).j ≤ charge H)
    (inc: ∀ f ∈ S,∀ a ∈ (L.assemble hs hc).live,f ∈ mark s a →
      ∀ P ∈ L.primes f,Witness s a P → L.allowed f a P → AtPrime s a P) :
    (L.assemble hs hc).Payable:=by
  refine ⟨hf.trans (head_fee H),?_⟩
  intro T A _ _ groups dis _ hb avoid
  refine retained_strategy msg full T A ?_ dis hb avoid hf
  intro P hP
  obtain ⟨many,sub,each⟩:=groups P hP
  refine ⟨many,fun _ ha => (mem_sdiff.mp (sub ha)).1,?_⟩
  intro a ha
  obtain ⟨witness,f,hf',on,hP',ok⟩:=each a ha
  exact inc f hf' a (sub ha) on P hP' witness ok

/-- Conditional on the local fee fitting the original charge, the original
settlement bounds still apply. -/
theorem settle (msg:Part19.Messages6979 w Γ s) (full:H.Full)
    (L:LocalPayments Γ s H S) (hp:Point Γ s R) (hs:RadicalFactors (Part21.generic R) S)
    (hc: ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark s a)
    (hf:L.price (shape4 H.product).b (shape4 H.product).j ≤ charge H)
    (inc: ∀ f ∈ S,∀ a ∈ (L.assemble hs hc).live,f ∈ mark s a →
      ∀ P ∈ L.primes f,Witness s a P → L.allowed f a P → AtPrime s a P) :
    Γ.card ≤ 266104228462741979 ∧ Γ.card ≤ 272222213754976429:=
  L.settle hp hs hc (payable msg full L hs hc hf inc)

theorem family {u:P1.Words} {del:Finset P1.I} (M:P1.ModelAt 34007 u del)
    (F:P1.FamilyAt 179604 M Γ) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2380) :
    ∃ (msg:Part19.Messages6979 M.word Γ F.scalar) (H:Head M.word),
      H.Full ∧ charge H ≤ 251220020465988654 ∧
      (∀ D:Proof07.Retained msg,∀ hb: (∀ P ∈ D.T,Branch M.word P),
        (∀ P ∈ D.T,H.product ∉ P) →
        Strategy H hb (fun P => (D.bin P).card) (251220020465988654 - charge H) ∧
        charge H + D.paid.card ≤ 251220020465988654) ∧
      ∃ R,Point Γ F.scalar R ∧ ∃ S,RadicalFactors (Part21.generic R) S ∧
        ∀ a ∈ Γ,∃ g ∈ S,g ∈ mark F.scalar a:=by
  have good:=Part21.good_of_family F hi
  have msg:Part19.Messages6979 M.word Γ F.scalar:=
    ⟨F.distinct,fun a ha => (good a ha).1,fun a ha => (good a ha).2⟩
  obtain ⟨R,hp⟩:=point_of_good good
  obtain ⟨H,full⟩:=full_head M.word
  exact ⟨msg,H,full,head_fee H,fun D hb ha =>
    ⟨strategy D full hb ha,accounting D full hb ha⟩,R,hp,point_factors hp⟩

end
end Koala6979.Solve12
