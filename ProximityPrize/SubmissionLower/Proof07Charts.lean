import ProximityPrize.SubmissionLower.Proof07Single

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41 (bank chart lowerBox)
open Part19 (Messages6979)
open scoped Classical BigOperators

def dot (v x:Shape):=v.b*x.b + v.j*x.j + v.t*x.t

def Eligible (root x:Shape):Prop:=
  InBox x root ∧ 1 ≤ x.b ∧ 2 ≤ x.j ∧ 3*x.t ≤ x.j ∧ x.j ≤ 2*x.b+x.t

def coverBox (root x:Shape):Shape:=
  if x.t = 0 then lowerBox x else ⟨x.b,x.j,min root.t (x.j/3)⟩

def coverChart (root x:Shape):=chart (coverBox root x)

theorem cover_valid {r x:Shape} (hx:Eligible r x) :
    (coverChart r x).j ≤ (coverChart r x).b ∧ 1 ≤ (coverChart r x).t ∧
      3*(coverChart r x).t+3 ≤ (coverChart r x).j:=by
  refine ⟨le_max_right _ _,?_,le_max_right _ _⟩
  change 1 ≤ (coverBox r x).t
  unfold Eligible InBox at hx
  unfold coverBox
  split
  · exact le_rfl
  · change 1 ≤ min _ _
    omega

def item (r x a:Shape):=B_A (coverChart r x) a bank

/-- It suffices to check a pair of boxes, regardless of the number
of irreducibles in the common point equation. There is no division
or rounding in the second comparison. -/
def PairCheck (r v a:Shape):Prop:=
  ∀ x,Eligible r x → item r x a ≤ dot v a ∧
    ∀ y,Eligible r y → x.b+y.b ≤ r.b → x.j+y.j ≤ r.j → y.b + 3*y.j ≤ x.b + 3*x.j →
      (r.j-x.j)*item r y a ≤ y.j*(dot v a-item r x a)

structure Packing (r v:Shape):Prop where
  first:PairCheck r v ⟨1,0,0⟩
  second:PairCheck r v ⟨1,2,0⟩
  third:PairCheck r v ⟨1,3,1⟩

section
variable {α:Type*} {r v a:Shape}
variable (A:Finset α) (x:α → Shape)

structure FitsRoot (A:Finset α) (x:α → Shape) (r:Shape):Prop where
  valid: ∀ i ∈ A,Eligible r (x i)
  b: ∑ i ∈ A,(x i).b ≤ r.b
  j: ∑ i ∈ A,(x i).j ≤ r.j

theorem pair_sum (h:FitsRoot A x r) (hc:PairCheck r v a) :
    (∑ i ∈ A,item r (x i) a) ≤ dot v a:=by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨z,hz,hmax⟩:=A.exists_max_image (fun i => (x i).b + 3*(x i).j) hn
  obtain ⟨h1,h2⟩:=hc _ (h.valid z hz)
  have hb:=h.b
  have hj:=h.j
  rw [← add_sum_erase _ _ hz] at hb hj ⊢
  let B:=A.erase z
  have hs:B ⊆ A:=erase_subset _ _
  have rest: (∑ i ∈ B,(x i).j) ≤ r.j-(x z).j:=by unfold B; omega
  have gain: (∑ i ∈ B,item r (x i) a) ≤ dot v a - item r (x z) a:=by
    rcases B.eq_empty_or_nonempty with he | ⟨u,hu⟩
    · rw [he,sum_empty]
      exact Nat.zero_le _
    have pos:0 < r.j-(x z).j:=
      lt_of_lt_of_le (by decide:0 < 2)
        ((h.valid u (hs hu)).2.2.1.trans
          ((single_le_sum (f:=fun i => (x i).j) (fun _ _ => Nat.zero_le _) hu).trans rest))
    refine Nat.le_of_mul_le_mul_left ?_ pos
    refine le_trans ?_ (Nat.mul_le_mul_right (dot v a - item r (x z) a) rest)
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    exact h2 _ (h.valid i (hs hi))
      ((Nat.add_le_add_left (single_le_sum (f:=fun j => (x j).b)
        (fun _ _ => Nat.zero_le _) hi) _).trans hb)
      ((Nat.add_le_add_left (single_le_sum (f:=fun j => (x j).j)
        (fun _ _ => Nat.zero_le _) hi) _).trans hj)
      (hmax i (hs hi))
  unfold B at gain
  omega

private theorem item_add {r x:Shape} (hx:Eligible r x) (a b:Shape) :
    item r x (a.plus b) = item r x a + item r x b:=
  B_A_add_left (cover_valid hx).1 (cover_valid hx).2.1 (cover_valid hx).2.2
    ⟨by decide,by decide⟩

private theorem item_scale {r x:Shape} (hx:Eligible r x) (a:Shape) (n:ℕ) :
    item r x (a.scale n) = n*item r x a:=by
  induction n with
  | zero =>
    have hz:=item_add hx (a.scale 0) (a.scale 0)
    rw [show (a.scale 0).plus (a.scale 0) = a.scale 0 by simp [Shape.scale,Shape.plus]] at hz
    omega
  | succ n ih =>
    rw [show a.scale (n+1) = (a.scale n).plus a by simp [Shape.scale,Shape.plus,Nat.succ_mul],
      item_add hx,ih,Nat.succ_mul]

/-- Extend all three price tests by exact additivity in the first slot. -/
theorem packing89 (h:FitsRoot A x r) (hc:Packing r v) (z:Shape)
    (hz:z.j ≤ 2*z.b+z.t ∧ 3*z.t ≤ z.j) :
    (∑ i ∈ A,item r (x i) z) ≤ dot v z:=by
  let a:Shape:= ⟨1,0,0⟩
  let b:Shape:= ⟨1,2,0⟩
  let c:Shape:= ⟨1,3,1⟩
  let m:=2*z.b+z.t-z.j
  let n:=z.j-3*z.t
  have he: (a.scale m).plus ((b.scale n).plus (c.scale (2*z.t))) = z.scale 2:=by
    rcases z with ⟨zb,zj,zt⟩
    change zj ≤ 2*zb+zt ∧ 3*zt ≤ zj at hz
    simp only [Shape.scale,Shape.plus,a,b,c,m,n,mul_one,mul_zero]
    congr 1 <;> omega
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<2)
  rw [mul_sum]
  have split (i:α) (hi:i ∈ A):2 * item r (x i) z =
      m*item r (x i) a + (n*item r (x i) b + 2*z.t*item r (x i) c):=by
    rw [←item_scale (h.valid i hi),←he]
    rw [item_add (h.valid i hi),item_add (h.valid i hi),item_scale (h.valid i hi),
      item_scale (h.valid i hi),item_scale (h.valid i hi)]
  rw [sum_congr rfl split,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  refine (Nat.add_le_add (Nat.mul_le_mul_left m (pair_sum A x h hc.first))
    (Nat.add_le_add (Nat.mul_le_mul_left n (pair_sum A x h hc.second))
      (Nat.mul_le_mul_left (2*z.t) (pair_sum A x h hc.third)))).trans ?_
  change m*dot v a + (n*dot v b + 2*z.t*dot v c) ≤ 2*dot v z
  rw [show 2*dot v z = dot v (z.scale 2) by unfold dot Shape.scale;ring,←he]
  unfold dot Shape.plus Shape.scale
  apply le_of_eq
  ring
theorem packing_sum (h:FitsRoot A x r) (hc:Packing r v) (z:Shape)
    (hz:z.j ≤ z.b ∧ 3*z.t ≤ z.j) :
    (∑ i ∈ A,item r (x i) z) ≤ dot v z:=by
  exact packing89 A x h hc z ⟨by omega,hz.2⟩
end

theorem divisor_box {f W:GenJets} (hw:W ≠ 0) (hd:f ∣ W) :
    InBox (shape4 f) (shape4 W):=by
  obtain ⟨q,rfl⟩:=hd
  obtain ⟨hf,hq⟩:=mul_ne_zero_iff.mp hw
  obtain ⟨hb,hj,ht⟩:=shape4_mul_eq hf hq
  unfold InBox
  omega

/-- Distinct factors suffice for choosing charts. The equation to
be charged later will retain every multiplicity. -/
theorem point_factors (G:GenJets) (hne:G ≠ 0) :
    ∃ A:Finset GenJets,(∀ f ∈ A,Irreducible f ∧ f ∣ G) ∧
      (∑ f ∈ A,(shape4 f).b) ≤ (shape4 G).b ∧ (∑ f ∈ A,(shape4 f).j) ≤ (shape4 G).j ∧
      ∀ P:Surface,P.IsPrime → G ∈ P → ∃ f ∈ A,f ∈ P:=by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hne rfl).elim
  | h₂ u hu =>
    refine ⟨∅,by simp,by simp,by simp,fun P hP hm => ?_⟩
    exact (hP.ne_top (P.eq_top_of_isUnit_mem hm hu)).elim
  | h₃ a f ha hf ih =>
    obtain ⟨A,hir,hb,hj,hh⟩:=ih ha
    have he:=shape4_mul_eq hf.ne_zero ha
    refine ⟨insert f A,?_,?_,?_,?_⟩
    · intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact ⟨hf.irreducible,dvd_mul_right _ _⟩
      exact ⟨(hir g h).1,(hir g h).2.trans (dvd_mul_left _ _)⟩
    · by_cases h:f ∈ A
      · rw [insert_eq_of_mem h]; omega
      rw [sum_insert h]; omega
    · by_cases h:f ∈ A
      · rw [insert_eq_of_mem h]; omega
      rw [sum_insert h]; omega
    · intro P hp hm
      rcases hp.mem_or_mem hm with h | h
      · exact ⟨f,mem_insert_self _ _,h⟩
      obtain ⟨g,hg,hgP⟩:=hh P hp h
      exact ⟨g,mem_insert_of_mem hg,hgP⟩

namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable (D:Retained hm)

theorem charts {G:GenJets} {r:Shape} (hn:G ≠ 0) (hb:InBox (shape4 G) r)
    (hp:r.b < K1.p) (ht:r.t < K1.p) (hon: ∀ P ∈ D.T,G ∈ P) :
    ∃ (A:Finset GenJets) (part:GenJets → Finset Surface),
      FitsRoot A shape4 r ∧ D.T = A.biUnion part ∧ (A:Set GenJets).PairwiseDisjoint part ∧
      ∀ f ∈ A,Part41.CommonChart D.data (part f) (coverChart r (shape4 f)):=by
  obtain ⟨S,hir,hb',hj',hh⟩:=point_factors G hn
  let A:=S.filter D.meets
  have sub:A ⊆ S:=filter_subset _ _
  have elig (f:GenJets) (hf:f ∈ A):Eligible r (shape4 f):=by
    obtain ⟨P,hP,hfP⟩:= (mem_filter.mp hf).2
    obtain ⟨hj,hb''⟩:=D.indices hP (hir f (sub hf)).1.ne_zero hfP
    have h:=divisor_box hn (hir f (sub hf)).2
    exact ⟨⟨h.1.trans hb.1,h.2.1.trans hb.2.1,h.2.2.trans hb.2.2⟩,hb'',hj,
      (index_range f).2,(index_range f).1⟩
  have fit:FitsRoot A shape4 r:= ⟨elig,
    (sum_le_sum_of_subset sub).trans (hb'.trans hb.1),
    (sum_le_sum_of_subset sub).trans (hj'.trans hb.2.1)⟩
  have cov (P:Surface) (hP:P ∈ D.T): ∃ f ∈ A,f ∈ P:=by
    obtain ⟨f,hf,hfP⟩:=hh P (D.prime P hP) (hon P hP)
    exact ⟨f,mem_filter.mpr ⟨hf,P,hP,hfP⟩,hfP⟩
  obtain ⟨part,hcard,hs,hd⟩:=Part27.disjoint_assignment D.T A (fun P f => f ∈ P) cov
  have hd' : (A:Set GenJets).PairwiseDisjoint part:=fun i _ j _ h => hd i j h
  have he:A.biUnion part = D.T:=by
    refine eq_of_subset_of_card_le ?_ (by rw [card_biUnion hd',hcard])
    intro P hP
    obtain ⟨f,hf,hfp⟩:=mem_biUnion.mp hP
    exact (hs f hf P hfp).1
  refine ⟨A,part,fit,he.symm,hd',?_⟩
  intro f hf
  have hx:=elig f hf
  have hc:=cover_valid hx
  have hi:= (hir f (sub hf)).1
  refine ⟨hc.1,hc.2.1,hc.2.2,?_⟩
  by_cases hz: (shape4 f).t = 0
  · obtain ⟨g,hg,hgt,_,hgb,hgP⟩:=D.lower_chart hi (mem_filter.mp hf).2 hz
      (hx.1.1.trans_lt hp) (x:=shape4 f) ⟨le_rfl,le_rfl,le_rfl⟩
    refine ⟨g,hg,hgt.ge,by rw [hgt]; decide,?_,fun P hP =>
      hgP P (hs f hf P hP).1 (hs f hf P hP).2⟩
    simpa only [coverChart,coverBox,if_pos hz] using pad_shape hgb
  refine ⟨f,hi,Nat.one_le_iff_ne_zero.mpr hz,hx.1.2.2.trans_lt ht,?_,
    fun P hP => (hs f hf P hP).2⟩
  apply pad_shape
  simp only [coverBox,if_neg hz,InBox,le_refl,true_and]
  have h3:= (index_range f).2
  have:=hx.1.2.2
  omega

end Retained
end
end Koala6979.Proof07
