import ProximityPrize.SubmissionLower.Solve12Head
import ProximityPrize.SubmissionLower.Delay90
import ProximityPrize.SubmissionLower.Pressure88
import ProximityPrize.SubmissionLower.LowFactors6979
import ProximityPrize.SubmissionLower.AugMore88
import ProximityPrize.SubmissionLower.Large86
import ProximityPrize.SubmissionLower.ShiftedLedger
import ProximityPrize.SubmissionLower.Proof05
import ProximityPrize.SubmissionLower.GuardApply

section Pack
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



private theorem source2421 (w:Word) : Proof08.Source (Part21.U w) :=
  ⟨⟨Part21.layers,source_mass w⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩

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
  exact Proof08.retained_delay (source2421 w) hi ht H.ne he hc hnot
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
      Or.inl ⟨e,he,hcut.elim (fun h => h.trans hd)
        (fun h => extra_cutoff (H:=H) hi (fun dvd => avoid P hP (P.mem_of_dvd dvd hf)) h),hpay⟩⟩)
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
  have eg (i:ℕ) (hi:i < N):g i = (E ⟨i,hi⟩).val:=dite_eq_left hi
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


local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p



local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)



/-- Interface for the pressure payments. The small-factor bounds are only
    requested for the two cases that use a pressure meter. -/
def SmallEntry (D : Proof07.Retained hm) : Prop :=
  ∀ W : Jets, W ≠ 0 → InBox (shape4 W) bank → D.Modest86 W ∧ D.Modest88 W

structure MeterEntry (D : Proof07.Retained hm) (H : Head w) : Prop where
  initial : (shape4 H.product).b = 0 → D.Source86 jetColumns24000 → SmallEntry D →
    D.paid.card ≤ 261000000000000000
  panel : ∀ cap : ℕ, D.Source86 jetColumns24000 → SmallEntry D →
    PanelWindow D.data jetColumns24000 H.product →
    H.product ≠ 0 → (∀ P ∈ D.T, H.product ∉ P) →
    Part41.weight H.product ≤ 74 →
    PanelFee (shape4 H.product).b (shape4 H.product).j cap → D.paid.card ≤ cap

/-- Numerical certificates are separate from the original price books. -/
structure GuardEntry (D : Proof07.Retained hm) (H : Head w) : Prop where
  chart : ∀ r : Shape, 0 < r.t → 1 ≤ (shape4 H.product).t →
    ∀ d : ℕ, (d = 14 ∨ d = 3 ∧ decide (delay w H.product ≤ 3) = true) →
    GuardKey (shape4 H.product).b (shape4 H.product).j d r.b r.j r.t →
    Part41.Chart85 D.data r
  terminal : 1 ≤ (shape4 H.product).t → decide (delay w H.product ≤ 3) = true →
    GuardKey (shape4 H.product).b (shape4 H.product).j 3 0 0 0 → D.T.Nonempty → False

private theorem third2421 (H:Head w) (hj:3 ≤ (shape4 H.product).j) :
    Part28.third (shape4 H.product).b (shape4 H.product).j ≤ (shape4 H.product).t:=by
  apply Proof08.third_le
  rw [H.shape.2.1] at hj
  rw [H.shape.2.2]
  rcases H.factors.eq_empty_or_nonempty with h | ⟨f,hf⟩
  · rw [h,sum_empty] at hj
    omega
  exact lt_of_lt_of_le (H.top f hf).1 (single_le_sum (f:=fun g => (shape4 g).t)
    (fun _ _ => Nat.zero_le _) hf)

set_option maxHeartbeats 19000000 in
private theorem zero_head (H : Head w)
    (state : State (shape4 H.product).b (shape4 H.product).j)
    (free : 261000000000000000 ≤ Part27.combinedBudget - charge H) :
    (shape4 H.product).b = 0 := by
  have positive {b j : ℕ} (st : State b j) (hb : b ≠ 0) : 0 < reduced b j := by
    rcases st with ⟨rfl,rfl⟩ | ⟨hj,hj',hi,hb'⟩
    · exact (hb rfl).elim
    have test : every (fun a => decide (j ≤ 3*a → 0 < reduced a j)) (lastB j) = true := by
      interval_cases j <;> decide +kernel
    exact (of_decide_eq_true (every_spec test hb')) hi
  by_contra hb
  have red := positive state hb
  have old := red.trans_le (reduced_le _ _)
  change 261000000000000000 ≤ 261000000000000000 - charge H at free
  unfold charge at free
  dsimp only at free
  split at free <;> omega

private theorem conclusion2421 (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (state : State (shape4 H.product).b (shape4 H.product).j)
    (meter : MeterEntry D H) (guards : GuardEntry D H) :
    D.paid.card ≤ Part27.combinedBudget-charge H := by
  have src:D.Source86 jetColumns24000:=
    ⟨columns_down,columns_box,columns_card,cases_on branches,
      retained_supply (fun P => (D.bin P).card) branches⟩
  have modest (hsize : (shape4 H.product).b+5*(shape4 H.product).j ≤ 74) (W:Jets) (hn:W≠0) (hw:InBox (shape4 W) bank):D.Modest86 W ∧ D.Modest88 W:=by
    constructor
    · intro f hir hd hlt
      have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
      have hs:=small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
        (fun h => medium86 (hsize.trans (by decide : 74 ≤ 77)) (eligible D hir hb h) hlt)
      have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
        (hs.input branches avoid)
      rw [mul_one] at hc
      exact hc
    intro f hir hd hlt
    have hb:=Proof05.box_trans (Proof05.box_dvd hn hd) hw
    have hs:=small D full avoid hir (hb.1.trans_lt (by decide:bank.b < K1.p))
      (fun h => medium_tilted88 (hsize.trans (by decide : 74 ≤ 77)) (eligible D hir hb h) hlt)
    have hc:=Part41.direct_price D.data D.mixed hir.ne_zero
      (hs.input branches avoid)
    rw [mul_one] at hc
    exact hc
  rcases D.T.eq_empty_or_nonempty with he | ne
  · rw [D.paid_card,he,sum_empty]
    exact Nat.zero_le _
  have pos (hj:3 ≤ (shape4 H.product).j):1 ≤ (shape4 H.product).t:=
    (le_max_left _ _).trans (third2421 H hj)

  cases (head_route2421 H state).2 with
  | initial hsize fee =>
    exact (meter.initial (zero_head H state fee) src (modest hsize)).trans fee
  | panel hj hsize fee =>
    obtain ⟨window⟩ := panelWindow (fun P => (D.bin P).card) branches H
    exact meter.panel _ src (modest hsize) window H.ne avoid hsize fee
  | packing hb hj hv hsize r v pack ok key hz hp ht fee =>
    have hpos := pos (by omega)
    obtain ⟨V,hv0,hvB,hvo⟩ := shiftedPack (fun P => (D.bin P).card) branches H avoid
      (by decide)
    obtain ⟨G,hg,hgB,hon⟩ := guards.chart r hz hpos 14 (Or.inl rfl) key
    have hcut : InBox ⟨5,6,1⟩ (shape4 H.product) := ⟨hb,hj,hpos⟩
    let residualBox := residual ⟨(shape4 H.product).b,(shape4 H.product).j,1⟩ 405
    have old : InBox residualBox bank :=
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩
    have hvB' : InBox (shape4 V) residualBox :=
      ⟨hvB.1,hvB.2.1,hvB.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left 405 hpos) _)⟩
    have paid := prices (m:=300) (u:=300) (p:=13920) (d:=416) («X»:=residualBox)
      D full branches avoid (raise_pack pack 300)
      (fun _ => boosted_item (hsize.trans (by decide : 74 ≤ 77)) hcut hv ok) fee (Or.inl rfl)
      old hp ht hv0 hvB' hg hgB hon
    rw [D.paid_card]
    exact paid.bound86 avoid hv (hsize.trans (by decide : 74 ≤ 77)) D.mixed hv0 (Proof05.box_trans hvB' old) hvo
  | direct hj a i l r cert d allowed key bounds =>
    obtain ⟨hb,hi,ht,hsize,hp,hz,hle⟩ := bounds
    obtain ⟨G,hg,hgB,hon⟩ := guards.chart r hz (pos hj) d allowed key
    have paid := cut (cap:=Part27.combinedBudget-charge H) D full avoid
      (priced_grow r cert hp hb hi (ht.trans (third2421 H hj)) hsize hle)
    obtain ⟨fee,cuts⟩:=paid.cuts branches avoid D.mixed
    have fits:Part27.Fits r.b r.j r.t G:=by
      obtain ⟨a,b,c⟩:=Proof07.wd_shape G
      rw [Part27.fits_iff,←a,←b,←c]
      exact hgB
    rw [D.paid_card]
    exact Part27.root_assignment D.T D.prime D.free hg fits hon (fun P=>(D.bin P).card) fee _
      (fun g hi hf he => (cuts g hi hf he).1)
      (fun g hi hf he => (cuts g hi hf he).2)


  | exhausted hj he key =>
    exact (guards.terminal (pos hj) he key ne).elim

theorem accountAll2421 (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (state : State (shape4 H.product).b (shape4 H.product).j)
    (meter : MeterEntry D H) (guards : GuardEntry D H) :
    charge H + D.paid.card ≤ 261000000000000000 := by
  have hs := conclusion2421 D full branches avoid state meter guards
  have hf := (head_route2421 H state).1
  change charge H + _ ≤ Part27.combinedBudget
  exact (Nat.add_le_add (Nat.le_refl (charge H)) hs).trans (Nat.add_sub_of_le hf).le

end
end Koala6979.Solve12
#print axioms Koala6979.Solve12.accountAll2421
end Pack

section Pack
/-! Turn the projected row tests into the two actual alternatives:
a common polynomial of the requested shape, or empty retention. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6977.HigherDetect (sym_iff)
open Part41 (box86 mult86)
open scoped Classical BigOperators

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
  {H : Head w} {i d : ℕ} {Q : Jets}

def Catalog : Prop := ∀ {b j h «X» «Y» «Z» : ℕ}, GuardKey b j h «X» «Y» «Z» →
  ∃ n, Duo.guardTest b j h «X» «Y» «Z» n = true

private theorem copies (H : Head w)
    (allow : d = 14 ∨ d = 3 ∧ decide (delay w H.product ≤ 3) = true) :
    ∀ i, ∀ W ∈ Part21.U w (d+i), H.product^i ∣ W := by
  intro k W hW
  rcases allow with rfl | ⟨rfl,h⟩
  · have hi := H.early.span (14+k) hW
    rw [show 14+k-14=k by omega] at hi
    exact hi
  have hi := of_decide_eq_true h
  exact (pow_dvd_pow H.product (by omega : k ≤ 3+k-delay w H.product)).trans
    ((delay_spec w H.product).span (3+k) hW)

private theorem retained_order (D : Proof07.Retained hm)
    (branches : ∀ P ∈ D.T, Branch w P) (avoid : ∀ P ∈ D.T, H.product ∉ P)
    (hQ : H.product^i * Q ∈ Part21.U w (d+i)) :
    Part41.OnAll D.data (i+d-3) Q := by
  refine Part41.onAll_cancel D.data avoid (d:=i) ?_
  intro P hP
  letI : P.IsPrime := (branches P hP).prime
  rw [Nat.add_comm i d]
  exact (sym_iff (P:=P) (f:=H.product^i * Q) (r:=d+i-3)).mpr
    ((branches P hP).retains.span (branches P hP).prime (d+i) hQ)

private theorem cannot_fit (D : Proof07.Retained hm) (r : Shape)
    (hz : 0 < r.t) (h : ¬Part41.Chart85 D.data r) (hi : 0 < i) (hd : 3 ≤ d)
    (hq : Q ≠ 0) (hon : Part41.OnAll D.data (i+d-3) Q) :
    ∃ m ∈ Q.support, Duo.outside d r.b r.j r.t i m := by
  by_contra! bad
  have hs : Part27.Fits (box86 r (i+d-3)).b (box86 r (i+d-3)).j
      (box86 r (i+d-3)).t Q := by
    intro m hm
    have hb := bad m hm
    simp only [Duo.outside,hz.ne',ite_false,not_not,TaperDebit.grade] at hb
    exact hb
  let k := i+d-3
  have hmul : 2*K1.p ≤ k * mult86 k :=
    (Nat.lt_mul_div_succ _ (by unfold k; omega : 0 < k)).le
  obtain ⟨G,hG,hg,hp⟩ := Part41.common_block D.data D.height hmul hq hon
    (Proof07.fits_shape (s:=box86 r k) hs)
  have hc := (Part41.box_ok86 r k).2
  exact h ⟨G,hG,⟨hg.1.trans hc.1,hg.2.1.trans hc.2.1,hg.2.2.trans hc.2.2⟩,hp⟩

theorem guard_entry (D : Proof07.Retained hm)
    (branches : ∀ P ∈ D.T, Branch w P) (avoid : ∀ P ∈ D.T, H.product ∉ P)
    (facts : Duo.Formulas GenericField) (rows : Duo.Data (Part21.U w) Part21.layers)
    (catalog : Catalog) : GuardEntry D H := by
  constructor
  · intro r hz hpos d allowed key
    obtain ⟨n,price⟩ := catalog key
    by_contra h
    have hl : 3 ≤ d ∧ d ≤ Part21.layers := by
      have hN : 14 ≤ Part21.layers := by decide
      omega
    refine Duo.reject_actual facts rows H.ne hl.2 le_rfl le_rfl hpos
      (copies H allowed) ?_ price
    intro i hi Q hQ hq
    exact cannot_fit D r hz h hi hl.1 hq (retained_order D branches avoid hQ)
  · intro hpos he key ne
    obtain ⟨P,hP⟩ := ne
    obtain ⟨n,price⟩ := catalog key
    refine Duo.reject_actual facts rows H.ne (by decide : 3 ≤ Part21.layers) le_rfl le_rfl
      hpos (copies H (Or.inr ⟨rfl,he⟩)) ?_ price
    intro i _ Q hQ hq
    have on := retained_order D branches avoid hQ
    rw [show i+3-3=i by omega] at on
    letI : P.IsPrime := D.prime P hP
    have localOrd : Part27.LocalOrder P Q i :=
      (sym_iff (P:=P) (r:=i) (f:=Q)).mp (on P hP)
    have ht : InBox (shape4 Q) Part41.bank :=
      Proof05.box_trans (Proof05.box_dvd (mul_ne_zero (pow_ne_zero i H.ne) hq)
        (dvd_mul_left Q (H.product^i))) (bank_box _ hQ)
    have fits : Part27.Fits 32160 13920 4320 Q := by
      obtain ⟨a,b,c⟩ := Proof07.wd_shape Q
      rw [Part27.fits_iff,←a,←b,←c]
      exact ht
    exact Part27.transverse_term (D.free P hP) (by decide : 13920 < Part27.primeSize)
      hq fits (Part27.hasse_of_local (D.prime P hP) localOrd)

theorem accountGuarded (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T,Branch w P) (avoid : ∀ P ∈ D.T,H.product ∉ P)
    (state : State (shape4 H.product).b (shape4 H.product).j)
    (meter : MeterEntry D H) (facts : Duo.Formulas GenericField)
    (rows : Duo.Data (Part21.U w) Part21.layers) (catalog : Catalog) :
    charge H + D.paid.card ≤ 261000000000000000 :=
  accountAll2421 D full branches avoid state meter (guard_entry D branches avoid facts rows catalog)

end
end Koala6979.Solve12
#print axioms Koala6979.Solve12.accountGuarded
end Pack
