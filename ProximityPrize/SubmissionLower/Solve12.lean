import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Solve12Profile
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

end
end Koala6979.Solve12
