import ProximityPrize.SubmissionLower.Solve12
import ProximityPrize.SubmissionLower.Solve12ShapeVolume

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

namespace Koala6979.Solve12
noncomputable section

open Finset Join03 MvPolynomial UniqueFactorizationMonoid
open P1 (K)
open K1_13 (Geom Shape InBox embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Koala6978.Jet4.Subcase2bCore
open Proof07 (Eligible Packing smallCost debit dot)
open Part41 (bank ch clip residual)
open scoped BigOperators Classical

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom Polynomial.C_injective K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance : Infinite GenericField :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
variable {H : Head w} {W G : Jets} {root «X» v : Shape} {n u p r cap : ℕ}

private structure PackedSplit (P : Shape → Prop) (W H:Jets) (n:ℕ) (v:ℕ → Jets):Prop where
  eq:W = H * (∏ i ∈ range n,v i)
  large: ∀ f:Jets,Irreducible f → f ∣ H → P (shape4 f)
  small: ∀ i ∈ range n,Irreducible (v i) ∧ ¬ P (shape4 (v i))

private theorem packed_split (P : Shape → Prop) {W:Jets} (hn:W ≠ 0) :
    ∃ H n v,PackedSplit P W H n v:=by
  classical
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    exact ⟨u,0,fun _ => 1,by simp,fun f hf hd =>
      (hf.not_isUnit (isUnit_of_dvd_unit hd hu)).elim,by simp⟩
  | h₃ a p ha hp ih =>
    obtain ⟨H,n,v,h⟩:=ih ha
    by_cases hbig:P (shape4 p)
    · refine ⟨p*H,n,v,?_,?_,h.small⟩
      · rw [mul_assoc,← h.eq]
      · intro f hf hd
        rcases hf.prime.dvd_or_dvd hd with hfp | hfH
        · rcases hp.irreducible.dvd_iff.mp hfp with hu | he
          · exact (hf.not_isUnit hu).elim
          obtain ⟨hb,hj,ht⟩ := Proof05.box_dvd hf.ne_zero he.dvd
          obtain ⟨hb',hj',ht'⟩ := Proof05.box_dvd hp.ne_zero he.symm.dvd
          have hs : shape4 f = shape4 p := by
            calc
              shape4 f = ⟨(shape4 f).b,(shape4 f).j,(shape4 f).t⟩ := by cases shape4 f; rfl
              _ = ⟨(shape4 p).b,(shape4 p).j,(shape4 p).t⟩ := by
                rw [Nat.le_antisymm hb hb',Nat.le_antisymm hj hj',Nat.le_antisymm ht ht']
              _ = shape4 p := by cases shape4 p; rfl
          exact hs.symm ▸ hbig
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
          exact ⟨hp.irreducible,hbig⟩
        · rw [show v' i = v i from if_neg he]
          exact h.small i (mem_range.mpr (by have:=mem_range.mp hi; omega))

private theorem packedBill {big:Jets} {a:ℕ → Jets}
    (heq:W = big * (∏ i ∈ range n,a i)) (hn:W ≠ 0) (hw:InBox (shape4 W) «X»)
    (gap:p = 13920 ∨ (p = 32160 ∧ «X» = bank)) (v:Shape) :
    dot v (ch (shape4 big)) + (∑ i ∈ range n,smallCost p v (shape4 (a i))) ≤
      dot v (clip «X»):=by
  have hprod : big * (∏ i ∈ range n,a i) ≠ 0 := heq ▸ hn
  have hs := Proof05.sum_shape (range n) a (prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod))
  obtain ⟨hb,hj,ht⟩ := shape4_mul_eq (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)
  rw [← heq,hs.1] at hb
  rw [← heq,hs.2.1] at hj
  rw [← heq,hs.2.2] at ht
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


/-- Price a packed equation with a companion test for each factor that has been
assigned to the common companion. -/
theorem packedPayment (D : Proof07.Retained hm) (hb : ∀ P ∈ D.T, Branch w P)
    (avoid : ∀ P ∈ D.T,H.product ∉ P) (big : Shape → Prop)
    (pack : Packing root v)
    (hescape : ∀ f : Jets, Irreducible f → InBox (shape4 f) bank → big (shape4 f) →
      ∃ Q ∈ Part41.layer (data (fun P => (D.bin P).card) hb) jetColumns24000 u, ¬ f ∣ Q)
    (hsmall : ∀ f : Jets, Irreducible f → InBox (shape4 f) bank → ¬ big (shape4 f) →
      Small H D.T u f (smallCost p v (shape4 f)))
    (budget : dot v (clip «X») < 1920*u*r*(cap+1))
    (gap : p = 13920 ∨ (p = 32160 ∧ «X» = bank)) (hx : InBox «X» bank)
    (hp : root.b < K1.p) (ht : root.t < K1.p)
    (hn : W ≠ 0) (hw : InBox (shape4 W) «X»)
    (ho : Part41.OnAll (data (fun P => (D.bin P).card) hb) r W)
    (hg : G ≠ 0) (hgb : InBox (shape4 G) root) (hon : ∀ P ∈ D.T,G ∈ P) :
    D.paid.card ≤ cap := by
  let E := data (fun P => (D.bin P).card) hb
  obtain ⟨B,k,f,sp⟩ := packed_split big hn
  obtain ⟨A,part,hfit,hcover,hdis,hchart⟩ := D.charts hg hgb hp ht hon
  have hfbox (g : Jets) (hd : g ∣ W) : InBox (shape4 g) bank :=
    Proof05.box_trans (Proof05.box_trans (Proof05.box_dvd hn hd) hw) hx
  have hBn : B ≠ 0 := left_ne_zero_of_mul (sp.eq ▸ hn)
  have hprod : (∏ i ∈ range k,f i) ≠ 0 := right_ne_zero_of_mul (sp.eq ▸ hn)
  have hlarge : 1920*u * Part41.mass E D.T B ≤
      ∑ z ∈ A,B_A (Proof07.coverChart root (shape4 z)) (ch (shape4 B)) bank := by
    by_cases hunit : IsUnit B
    · change 1920*u * Part41.mass E E.T B ≤ _
      rw [Part41.mass_unit E hunit,mul_zero]
      exact Nat.zero_le _
    have hwitness (g : Jets) (hi : Irreducible g) (hd : g ∣ B) :
        ∃ Q ∈ Part41.layer E jetColumns24000 u, ¬ g ∣ Q := by
      have hBW : B ∣ W := by rw [sp.eq]; exact dvd_mul_right _ _
      exact hescape g hi (hfbox g (hd.trans hBW)) (sp.large g hi hd)
    obtain ⟨Q,hQ,hQ0,hcop⟩ := Part41.avoid_product hBn hunit hwitness
    exact Part41.price_on_charts E D.mixed A part (fun z => Proof07.coverChart root (shape4 z))
      hcover hdis hchart hBn hQ0 hcop
      (mem_box4Submodule_iff.mp (Part41.layer_box E columns_box u hQ))
      ((Part41.mem_layer E).mp hQ).2
  have hitems (i : ℕ) (hi : i ∈ range k) :
      1920*u * Part41.mass E D.T (f i) ≤ smallCost p v (shape4 (f i)) := by
    have hd : f i ∣ W := by rw [sp.eq]; exact (dvd_prod_of_mem f hi).trans (dvd_mul_left _ _)
    obtain ⟨hir,hclass⟩ := sp.small i hi
    exact Part41.direct_price E D.mixed hir.ne_zero
      ((hsmall _ hir (hfbox _ hd) hclass).input hb avoid)
  have hpay : r * D.paid.card ≤ Part41.mass E D.T W := by
    rw [D.paid_card,mul_sum]
    exact sum_le_sum fun P hP => Nat.mul_le_mul_right _ (E.order P hP r W hn (ho P hP))
  have hpack := Proof07.packing_sum A shape4 hfit pack (ch (shape4 B))
    ⟨le_max_right _ _,(Proof07.index_range B).2⟩
  have htot : 1920*u * Part41.mass E D.T W ≤ dot v (clip «X») := by
    change 1920*u * Part41.mass E E.T W ≤ _
    rw [sp.eq,Part41.mass_mul E (additive _ hb) hBn hprod,
      Part41.mass_prod E (additive _ hb) (range k) f hprod,mul_add,mul_sum]
    exact (Nat.add_le_add (hlarge.trans hpack) (sum_le_sum hitems)).trans
      (packedBill sp.eq hn hw gap v)
  apply Nat.le_of_lt_succ
  have h : (1920*u*r) * D.paid.card < (1920*u*r) * (cap+1) := by
    rw [mul_assoc (1920*u) r D.paid.card]
    exact ((Nat.mul_le_mul_left _ hpay).trans htot).trans_lt budget
  exact Nat.lt_of_mul_lt_mul_left h

end
end Koala6979.Solve12
