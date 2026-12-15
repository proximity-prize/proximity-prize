import ProximityPrize.SubmissionLower.Solve12PrefixPrice

/-! At the lower mass each realizable head uses one of three methods.
Only the empty and the two divided packing estimates enter as inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part41 (clip residual)
open Proof07 (dot)

def unitVector:Shape:=
  ⟨596723600080359014400,3481068098388762316800,69431124889255680000⟩

def tripleVector:Shape:=
  ⟨485467304738257612800,3030555392895300710400,28923425672566118400⟩

def ModestPrice (z:Shape) (cap:ℕ):Prop:=
  (InBox ⟨1,3,1⟩ z ∧ dot unitVector (clip (residual z 465)) < 1920*306*465*(cap+1)) ∨
  (InBox ⟨3,6,1⟩ z ∧ dot tripleVector (clip (residual z 465)) < 1920*306*465*(cap+1))

private theorem modest_row {b j:ℕ} (hj:3 ≤ j) (hu:j ≤ 11) (hi:j ≤ 3*b)
    (hb:b ≤ modestLast j) :
    ModestPrice ⟨b,j,1⟩ (LeftOver b j):=by
  interval_cases j <;> norm_num [modestLast] at hb
  · have lo:1 ≤ b:=by omega
    interval_cases b <;> exact Or.inl ⟨by unfold InBox; decide,by decide⟩
  · have lo:2 ≤ b:=by omega
    interval_cases b <;> exact Or.inl ⟨by unfold InBox; decide,by decide⟩
  · have lo:2 ≤ b:=by omega
    interval_cases b <;> exact Or.inl ⟨by unfold InBox; decide,by decide⟩
  · have lo:2 ≤ b:=by omega
    interval_cases b <;> exact Or.inl ⟨by unfold InBox; decide,by decide⟩
  · have lo:3 ≤ b:=by omega
    interval_cases b <;> exact Or.inr ⟨by unfold InBox; decide,by decide⟩
  · have lo:3 ≤ b:=by omega
    interval_cases b <;> exact Or.inr ⟨by unfold InBox; decide,by decide⟩
  all_goals omega

theorem modest_cost {z:Shape} (hs:State z.b z.j) (ht:1 ≤ z.t)
    (hb:z.b ≤ modestLast z.j) (hj:3 ≤ z.j) :
    ModestPrice z (LeftOver z.b z.j):=by
  obtain ⟨_,hu,hi,_⟩:=Or.resolve_left hs (by omega)
  have hbox:InBox (residual z 465) (residual ⟨z.b,z.j,1⟩ 465):=
    ⟨le_rfl,le_rfl,Nat.sub_le_sub_left (Nat.mul_le_mul_left 465 ht) _⟩
  have h:=clip_mono hbox
  have mono (v:Shape):dot v (clip (residual z 465)) ≤
      dot v (clip (residual ⟨z.b,z.j,1⟩ 465)):=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left v.b h.1)
      (Nat.mul_le_mul_left v.j h.2.1)) (Nat.mul_le_mul_left v.t h.2.2)
  rcases modest_row hj hu hi hb with ⟨a,c⟩ | ⟨a,c⟩
  · exact Or.inl ⟨⟨a.1,a.2.1,ht⟩,(mono unitVector).trans_lt c⟩
  · exact Or.inr ⟨⟨a.1,a.2.1,ht⟩,(mono tripleVector).trans_lt c⟩

structure PackedBounds : Prop where
  empty : ∀ {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
    {H:Head w} (D:Proof07.Retained hm), H.Full →
    (∀ P ∈ D.T,Branch w P) → (∀ P ∈ D.T,H.product ∉ P) →
    (shape4 H.product).t = 0 → D.paid.card ≤ Part27.combinedBudget
  modest : ∀ {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
    {H:Head w} {cap:ℕ} (D:Proof07.Retained hm), H.Full →
    (∀ P ∈ D.T,Branch w P) → (∀ P ∈ D.T,H.product ∉ P) →
    1 ≤ (shape4 H.product).t → ModestPrice (shape4 H.product) cap → D.paid.card ≤ cap

variable {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w}

theorem accounting (packed:PackedBounds) (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P) :
    charge H + D.paid.card ≤ 258887452339893021:=by
  change charge H + D.paid.card ≤ Part27.combinedBudget
  by_cases hzero:(shape4 H.product).t = 0
  · have he:H.factors = ∅:=by
      by_contra hn
      obtain ⟨f,hf⟩:=nonempty_iff_ne_empty.mpr hn
      have ht:0 < (shape4 H.product).t:=by
        rw [H.shape.2.2]
        exact lt_of_lt_of_le (H.top f hf).1 (single_le_sum (f:=fun g => (shape4 g).t)
          (fun _ _ => Nat.zero_le _) hf)
      omega
    have free:charge H = 0:=by
      simp only [charge,H.shape.1,H.shape.2.1,he,sum_empty,show price 0 0 = 0 by rfl]
    rw [free,zero_add]
    exact packed.empty D full branches avoid hzero
  have ht:1 ≤ (shape4 H.product).t:=by omega
  have hfee:=head_fee H
  have hs:D.paid.card ≤ Part27.combinedBudget - charge H:=by
    rcases le_or_gt (shape4 H.product).b (modestLast (shape4 H.product).j) with hb | hb
    · have hj:3 ≤ (shape4 H.product).j:=by
        have:= (Proof07.index_range H.product).2
        omega
      exact packed.modest D full branches avoid ht (modest_cost (head_state H) ht hb hj)
    exact prefix_head_price D full branches avoid ht hb
  exact (Nat.add_le_add (Nat.le_refl (charge H)) hs).trans (Nat.add_sub_of_le hfee).le

end
end Koala6979.Solve12

