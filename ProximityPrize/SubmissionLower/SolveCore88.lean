import ProximityPrize.SubmissionLower.Delay90
import ProximityPrize.SubmissionLower.Conclusion88
import ProximityPrize.SubmissionLower.AugMore88
import ProximityPrize.SubmissionLower.Large86
import ProximityPrize.SubmissionLower.Solve12Ledger
import ProximityPrize.SubmissionLower.Proof05

/-!
Allocation 01. A retained assignment uses one set of bins from start to finish.
The full and divided strategies split occurrences of the supplied equation,
independently of the chart partition of the vanishing block.
-/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Koala6979.Solve12
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2b (genToGeo)
open Proof07 (Eligible Packing smallCost debit dot)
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
        (if 9 ≤ (shape4 g).j ∧ (shape4 g).j≠11 then 14 else 13):=by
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
open Proof07.Retained (Verified88)

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p



local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)


private theorem conclusion (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (ready:Verified88 0 422):
    D.paid.card ≤ Part27.combinedBudget-charge H:=by
  have src:D.Source86 jetColumns24000:=
    ⟨columns_down,columns_box,columns_card,cases_on branches,
      retained_supply (fun P => (D.bin P).card) branches⟩
  have modest (W:Jets) (hn:W≠0) (hw:InBox (shape4 W) bank):D.Modest86 W ∧ D.Modest88 W:=by
    constructor
    · intro f hir hd hlt
      have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
      have hs:=small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
        (fun h => medium86 (head_weight H) (eligible D hir hb h) hlt)
      have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
        (hs.input branches avoid)
      rw [mul_one] at hc
      exact hc
    intro f hir hd hlt
    have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
    have hs:=small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
      (fun h => medium_tilted88 (head_weight H) (eligible D hir hb h) hlt)
    have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
      (hs.input branches avoid)
    rw [mul_one] at hc
    exact hc
  rcases D.T.eq_empty_or_nonempty with he | ne
  · rw [D.paid_card,he,sum_empty]
    exact Nat.zero_le _
  have pos (hj:3 ≤ (shape4 H.product).j):1 ≤ (shape4 H.product).t:=
    (le_max_left _ _).trans (head_third H hj)
  obtain ⟨E,hl,hs,sub,pow⟩:=augMore88 (fun P => (D.bin P).card) branches H
  have obtain_chart {k s z:ℕ} (r:Shape) (hpos:1≤(shape4 H.product).t)
      (test:Part41.Slices88.test88 413 14
        (Part41.Slices88.shrink88 ⟨(shape4 H.product).b,(shape4 H.product).j,1⟩ r) k s z=true) :
      Part41.Chart85 D.data r:=
    Part41.Slices88.shrinkChart88 (D:=D.data) (E:=E) (J:=jetColumns24000)
      (x:=⟨(shape4 H.product).b,(shape4 H.product).j,1⟩) (r:=r) columns_box columns_card D.height
      (fun i hi=>hl i (by omega)) hs sub H.ne avoid pow le_rfl rfl hpos
      (Proof07.index_range H.product).2 test
  cases head_route H with
  | initial h =>
    have losses:=Part41.losses_of_prime_cases D.data src.down src.box D.height src.cases
      (show 765<766 by decide)
    have one:(shape4 (1:Jets)).b=0 ∧ (shape4 (1:Jets)).j=0:=by
      simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
    refine le_trans ?_ h
    refine Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
      (cap:=261000000000000000) ⟨src,D.data,1,430,3,Or.inl ⟨rfl,rfl⟩,fun i hi=>losses i (by omega),losses,
        src.supply,fun _=>le_rfl,one_ne_zero,?_,?_,?_,?_,modest⟩ ready
    · intro P hP
      exact (D.prime P hP).one_notMem
    · simp [Part41.weight,one.1,one.2]
    · simp
    rw [one.1,one.2]
    unfold Budget88
    decide
  | panel hj fee =>
    exact Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
      (cap:=Part27.combinedBudget-charge H) ⟨src,E,H.product,413,14,Or.inr ⟨rfl,rfl⟩,fun i hi=>hl i (by omega),hl,
        hs,sub,H.ne,avoid,(head_weight H).trans_lt (by decide :74 < 335),pow,fee,modest⟩ ready


  | packing hb hj hv r v pack ok k s z test hp ht fee =>
    have hpos:=pos (by omega)
    obtain ⟨V,_,hv0,hvB,hvo,_⟩:=flex85 D branches avoid ne hpos 0 (Or.inl rfl)
    obtain ⟨G,hg,hgB,hon⟩:=obtain_chart r hpos test
    have hcut:InBox ⟨5,6,1⟩ (shape4 H.product):=⟨hb,hj,hpos⟩
    have old:InBox (box85 (shape4 H.product) 0) bank:=
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩
    have paid:=prices (m:=300) (u:=300) (p:=13920) (d:=413) («X»:=box85 (shape4 H.product) 0)
      D full branches avoid (raise_pack pack 300)
      (fun _ => boosted_item (head_weight H) hcut hv ok) fee (Or.inl rfl)
      old hp ht hv0 hvB hg hgB hon
    rw [D.paid_card]
    exact paid.bound86 avoid hv (head_weight H) D.mixed
      hv0 (Proof05.box_trans hvB old) hvo
  | direct hj a i l r cert k s z test bounds =>
    obtain ⟨G,hg,hgB,hon⟩:=obtain_chart r (pos hj) test
    obtain ⟨hb,hi,ht,hp,hle⟩:=bounds
    have paid:=cut (cap:=Part27.combinedBudget-charge H) D full avoid
      (priced88 r cert hp hb hi (ht.trans (head_third H hj)) (head_weight H) hle)
    obtain ⟨fee,cuts⟩:=paid.cuts branches avoid D.mixed
    have fits:Part27.Fits r.b r.j r.t G:=by
      obtain ⟨a,b,c⟩:=Proof07.wd_shape G
      rw [Part27.fits_iff,←a,←b,←c]
      exact hgB
    rw [D.paid_card]
    exact Part27.root_assignment D.T D.prime D.free hg fits hon (fun P=>(D.bin P).card) fee _
      (fun g hi hf he => (cuts g hi hf he).1)
      (fun g hi hf he => (cuts g hi hf he).2)

  | direct90 hj a i l r cert z test bounds =>
    obtain ⟨G,hg,hgB,hon⟩:=delayedChart90 (fun P => (D.bin P).card) branches H avoid (pos hj) (Proof07.index_range H.product).2 test
    obtain ⟨hb,hi,ht,hp,hle⟩:=bounds
    have paid:=cut (cap:=Part27.combinedBudget-charge H) D full avoid
      (priced88 r cert hp hb hi (ht.trans (head_third H hj)) (head_weight H) hle)
    obtain ⟨fee,cuts⟩:=paid.cuts branches avoid D.mixed
    have fits:Part27.Fits r.b r.j r.t G:=by
      obtain ⟨a,b,c⟩:=Proof07.wd_shape G
      rw [Part27.fits_iff,←a,←b,←c]
      exact hgB
    rw [D.paid_card]
    exact Part27.root_assignment D.T D.prime D.free hg fits hon (fun P=>(D.bin P).card) fee _
      (fun g hi hf he => (cuts g hi hf he).1)
      (fun g hi hf he => (cuts g hi hf he).2)

  | exhausted hj n short stop =>
    have ht:=pos hj
    have hs:=shape_eq H.product
    rw [hs.2.2] at ht
    rw [hs.1,hs.2.1] at short stop
    let L:=prefixLayers H.early H.ne ht branches avoid
    have he:=L.no_retention short stop D.free
    exact False.elim (ne.ne_empty he)


theorem accountAll88 (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (ready:Verified88 0 422):
    charge H + D.paid.card ≤ 261000000000000000:=by
  have hs:=conclusion D full branches avoid ready
  have hf:charge H ≤ Part27.combinedBudget:=head_fee H
  change charge H + _ ≤ Part27.combinedBudget
  exact (Nat.add_le_add (Nat.le_refl (charge H)) hs).trans (Nat.add_sub_of_le hf).le
end
end Koala6979.Solve12

