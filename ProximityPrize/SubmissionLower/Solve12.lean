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

def charge (H:Head w):=price (shape4 H.product).b (shape4 H.product).j

theorem delay_cutoff (full : H.Full) (hi : Irreducible f)
    (ht : 0 < (shape4 f).t) (hnot : ¬ f ∣ H.product)
    :
    Proof08.certifiedDelay (shape4 f).b (shape4 f).j (ν H.product) ≤ delay w f := by
  have he : Proof08.ByDelay (Part21.U w) H.product 14 :=
    fun i _ hx => H.early.span i hx
  have hc : Proof08.Complete (Part21.U w) H.product := by
    intro g hg hgt hd
    apply full g hg hgt
    have e:Proof08.floor85 (shape4 g).j - 1 =
        (if 12 ≤ (shape4 g).j then 14 else 13):=by
      unfold Proof08.floor85
      split <;> decide
    rw [←e]
    exact Nat.find_min' (delay_exists w g)
      (fun i W hW => hd i _ (Part21.generator_mem hW))
  exact Proof08.retained_delay (source w) hi ht H.ne he hc hnot
    (fun i _ hx => (delay_spec w f).span i hx) le_rfl

theorem small (D:Proof07.Retained hm) (full:H.Full)
    (avoid: ∀ P ∈ D.T,H.product ∉ P) (hi:Irreducible f) (hp: (shape4 f).b < K1.p)
    (rate:D.meets f → Direct (shape4 H.product) (shape4 f) u n) :
    Small H D.T u f n:=by
  by_cases meet:D.meets f
  · by_cases hz: (shape4 f).t = 0
    · obtain ⟨g,_,ht,hb,hreg⟩:=D.lower_lift hi hz hp meet
      exact Or.inr (Or.inl ⟨hz,⟨g,ht,hb,hreg⟩,(rate meet).1 hz⟩)
    have ht:=Nat.pos_of_ne_zero hz
    rcases (rate meet).2 ht with ⟨e,he,hcut,hpay⟩ | hesc
    case inr =>
      exact Or.inr (Or.inr ⟨hi,ht,(f.degreeOf_le_totalDegree 3).trans_lt hp,Or.inr ⟨hp,hesc⟩⟩)
    obtain ⟨P,hP,hf⟩:=meet
    have hd:=delay_cutoff full hi ht (fun dvd => avoid P hP (P.mem_of_dvd dvd hf))
    exact Or.inr (Or.inr ⟨hi,ht,(f.degreeOf_le_totalDegree 3).trans_lt hp,
      Or.inl ⟨e,he,hcut.trans hd,hpay⟩⟩)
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
    (rate: ∀ x,Eligible bank x → ¬ Dual84.Large m x.b x.j →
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

open K1_13 (Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Proof07.Retained (Allow86)

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p


private theorem broad86 (D:Proof07.Retained hm) (full:H.Full)
    (branches:∀ P ∈ D.T,Branch w P) (avoid:∀ P ∈ D.T,H.product ∉ P)
    (hn:W ≠ 0) (hw:InBox (shape4 W) bank) (ho:Part41.OnAll D.data d W)
    (hf:Join03.Forced86 (fun P => (D.bin P).card) branches W)
    (bill:Allow86 (shape4 W) d cap) :
    (∑ P ∈ D.T,(D.bin P).card) ≤ cap:=by
  have src:D.Source86 jetColumns24000:=
    ⟨columns_down,columns_box,columns_card,cases_on branches,
      retained_supply (fun P => (D.bin P).card) branches⟩
  rw [← D.paid_card]
  refine Proof07.Retained.settle86 src (W:=W) (r:=d) ⟨hn,ho,hw,?_,bill,hf⟩
  intro f hir hd hlt
  have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
  have hs:=small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
    (fun h => medium86 (head_weight H) (eligible D hir hb h) hlt)
  have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
    (hs.input branches avoid)
  rw [mul_one] at hc
  exact hc

theorem strategy_at (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    ∀ cap,Part27.combinedBudget - charge H ≤ cap →
      Strategy H branches (fun P => (D.bin P).card) cap:=by
  intro cap hc
  left
  intro W G hn hw ho _ _ _
  right
  refine le_trans ?_ hc
  rcases D.T.eq_empty_or_nonempty with he | ne
  · rw [he,sum_empty]
    exact Nat.zero_le _
  have pos (hj:3 ≤ (shape4 H.product).j):1 ≤ (shape4 H.product).t:=
    (le_max_left _ _).trans (head_third H hj)
  have hr:=head_route H
  cases hr with
  | initial h =>
    obtain ⟨V,hv,hB,hO,hF⟩:=initial86 (fun P => (D.bin P).card) branches
    have base:Allow86 bank 450 255890000000000000:=by unfold Allow86; decide
    exact broad86 D full branches avoid hv hB hO hF (base.mono hB h)
  | panel hj fee =>
    have hpos:=pos hj
    have hs:InBox ⟨1,3,1⟩ (shape4 H.product):=by
      have := Proof07.index_range H.product
      unfold InBox
      dsimp
      omega
    obtain ⟨V,hv,hB,hO,hF⟩:=divided86 (fun P => (D.bin P).card) branches H hs avoid
      ((head_weight H).trans_lt (by decide :71 < 335))
    have hs':InBox (shape4 V) (box85 (shape4 H.product) 0):=
      ⟨hB.1,hB.2.1,hB.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left 434 hpos) 4320)⟩
    exact broad86 D full branches avoid hv
      (Proof05.box_trans hs' ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩)
      hO hF (fee.mono hs' le_rfl)
  | packing hb hj hv n short s v pack ok bound hp ht fee =>
    have hpos:=pos (by omega)
    obtain ⟨V,F,hv0,hvB,hvo,hf,hfB,hon⟩:=flex85 D branches avoid ne hpos n short
    have hcut:InBox ⟨5,5,1⟩ (shape4 H.product):=⟨hb,hj,hpos⟩
    have old:InBox (box85 (shape4 H.product) n) bank:=
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩
    have paid:=prices D full branches avoid (raise_pack pack 288)
      (fun _ => boosted_item (head_weight H) hcut hv ok) fee (Or.inl rfl)
      old hp ht hv0 hvB hf (Proof05.box_trans hfB bound) hon
    exact paid.bound avoid D.mixed (k:=393) (Or.inr ⟨rfl,rfl,rfl⟩)
      hv0 (Proof05.box_trans hvB old) hvo
  | strong hb hj hv n short s v pack ok bound hp ht fee =>
    have hpos:=pos (by omega)
    obtain ⟨V,F,hv0,hvB,hvo,hf,hfB,hon⟩:=flex85 D branches avoid ne hpos n short
    have hcut:InBox ⟨5,5,1⟩ (shape4 H.product):=⟨hb,hj,hpos⟩
    have old:InBox (box85 (shape4 H.product) n) bank:=
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩
    have paid:=prices D full branches avoid (raise_pack pack 293)
      (fun _ => booster_item (head_weight H) hcut hv ok) fee (Or.inl rfl)
      old hp ht hv0 hvB hf (Proof05.box_trans hfB bound) hon
    exact paid.bound86 avoid D.mixed
      hv0 (Proof05.box_trans hvB old) hvo
  | crossed hj n l tab h =>
    have paid:=cut D full avoid
      (prefix_test tab rfl rfl (head_third H hj) (head_weight H) h)
    exact Strategy.bound (Or.inr (Or.inr ⟨pos hj,D.free,n,tab.short,Or.inl paid⟩)
      : Strategy H branches (fun P => (D.bin P).card) _) avoid D.mixed
  | exhausted hj n short stop =>
    have ht:=pos hj
    have hs:=shape_eq H.product
    rw [hs.2.2] at ht
    rw [hs.1,hs.2.1] at short stop
    let L:=prefixLayers H.early H.ne ht branches avoid
    have he:=L.no_retention short stop D.free
    exact False.elim (ne.ne_empty he)

theorem strategy (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    Strategy H branches (fun P => (D.bin P).card) (Part27.combinedBudget - charge H):=
  strategy_at D full branches avoid _ le_rfl

theorem accounting (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    charge H + D.paid.card ≤ 255890000000000000:=by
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
    Γ.card ≤ 274751108865957207 ∧ Γ.card ≤ 274751108865957207:=
  L.settle hp hs hc (payable msg full L hs hc hf inc)

theorem family {u:P1.Words} {del:Finset P1.I} (M:P1.ModelAt 34067 u del)
    (F:P1.FamilyAt 179574 M Γ) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2415) :
    ∃ (msg:Part19.Messages6979 M.word Γ F.scalar) (H:Head M.word),
      H.Full ∧ charge H ≤ 255890000000000000 ∧
      (∀ D:Proof07.Retained msg,∀ hb: (∀ P ∈ D.T,Branch M.word P),
        (∀ P ∈ D.T,H.product ∉ P) →
        Strategy H hb (fun P => (D.bin P).card) (255890000000000000 - charge H) ∧
        charge H + D.paid.card ≤ 255890000000000000) ∧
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
