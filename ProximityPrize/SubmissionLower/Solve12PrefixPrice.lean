import ProximityPrize.SubmissionLower.Proof08Tables
import ProximityPrize.SubmissionLower.Solve12Ledger
import ProximityPrize.SubmissionLower.Solve12

/-! The large early shapes use the first layer after the projected
prefix. Every price is charged to the same retained assignment. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (Eligible)
open Proof08 (Priced prefixPlan Certified LowCertified)
open scoped Classical

def modestLast : ℕ → ℕ
  | 3 => 27
  | 4 => 24
  | 5 => 21
  | 6 => 18
  | 7 => 14
  | 8 => 9
  | _ => 0

variable {b j n cap:ℕ} {z:Shape}
  {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w}

theorem prefix_test (guard:(Part27.rootBox b j n).b < K1.p)
    (tab:Certified (prefixPlan b j n cap) ∧ LowCertified (prefixPlan b j n cap))
    (hb:z.b = b) (hj:z.j = j) (ht:Part28.third b j ≤ z.t)
    (hz:z.b+5*z.j ≤ 66):PrefixTest z (Part27.rootBox b j n) cap:=by
  let p:=prefixPlan b j n cap
  refine ⟨guard,?_⟩
  intro x hx
  have hfit:Eligible ⟨p.X,p.Y,p.Z⟩ x:=hx
  have hm:x.b+5*x.j ≤ p.M:=
    Nat.add_le_add hfit.1.1 (Nat.mul_le_mul_left 5 hfit.1.2.1)
  have hv:p.v ≤ z.b+5*z.j:=Nat.add_le_add hb.ge (Nat.mul_le_mul_left 5 hj.ge)
  have hcut:InBox p.cut z:= ⟨hb.ge,hj.ge,ht⟩
  obtain ⟨k,ha,h⟩:=ticket (p:=p) tab hfit hm hv hz hcut
  have h₀:p.u = 0:=rfl
  have hq:= (Or.resolve_right ha (fun h => h.1.ne' h₀)).2
  refine ⟨k,h,?_⟩
  have hidx:=hx.2.2.1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega:0 < x.j),Nat.mul_comm (cap+1)]
  exact hq

theorem expensive (hj:3 ≤ j) (hu:j ≤ 11) (hi:j ≤ 3*b)
    (hb:b ≤ lastB j) (hl:modestLast j < b) :
    Priced b j (LeftOver b j):=by
  interval_cases j
  · have high:b ≤ 39:=hb
    have low:28 ≤ b:=by
      change 27 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_28_3
    · exact Proof08.prefix_29_3
    · exact Proof08.prefix_30_3
    · exact Proof08.prefix_31_3
    · exact Proof08.prefix_32_3
    · exact Proof08.prefix_33_3
    · exact Proof08.prefix_34_3
    · exact Proof08.prefix_35_3
    · exact Proof08.prefix_36_3
    · exact Proof08.prefix_37_3
    · exact Proof08.prefix_38_3
    · exact Proof08.prefix_39_3
  · have high:b ≤ 37:=hb
    have low:25 ≤ b:=by
      change 24 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_25_4
    · exact Proof08.prefix_26_4
    · exact Proof08.prefix_27_4
    · exact Proof08.prefix_28_4
    · exact Proof08.prefix_29_4
    · exact Proof08.prefix_30_4
    · exact Proof08.prefix_31_4
    · exact Proof08.prefix_32_4
    · exact Proof08.prefix_33_4
    · exact Proof08.prefix_34_4
    · exact Proof08.prefix_35_4
    · exact Proof08.prefix_36_4
    · exact Proof08.prefix_37_4
  · have high:b ≤ 34:=hb
    have low:22 ≤ b:=by
      change 21 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_22_5
    · exact Proof08.prefix_23_5
    · exact Proof08.prefix_24_5
    · exact Proof08.prefix_25_5
    · exact Proof08.prefix_26_5
    · exact Proof08.prefix_27_5
    · exact Proof08.prefix_28_5
    · exact Proof08.prefix_29_5
    · exact Proof08.prefix_30_5
    · exact Proof08.prefix_31_5
    · exact Proof08.prefix_32_5
    · exact Proof08.prefix_33_5
    · exact Proof08.prefix_34_5
  · have high:b ≤ 32:=hb
    have low:19 ≤ b:=by
      change 18 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_19_6
    · exact Proof08.prefix_20_6
    · exact Proof08.prefix_21_6
    · exact Proof08.prefix_22_6
    · exact Proof08.prefix_23_6
    · exact Proof08.prefix_24_6
    · exact Proof08.prefix_25_6
    · exact Proof08.prefix_26_6
    · exact Proof08.prefix_27_6
    · exact Proof08.prefix_28_6
    · exact Proof08.prefix_29_6
    · exact Proof08.prefix_30_6
    · exact Proof08.prefix_31_6
    · exact Proof08.prefix_32_6
  · have high:b ≤ 29:=hb
    have low:15 ≤ b:=by
      change 14 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_15_7
    · exact Proof08.prefix_16_7
    · exact Proof08.prefix_17_7
    · exact Proof08.prefix_18_7
    · exact Proof08.prefix_19_7
    · exact Proof08.prefix_20_7
    · exact Proof08.prefix_21_7
    · exact Proof08.prefix_22_7
    · exact Proof08.prefix_23_7
    · exact Proof08.prefix_24_7
    · exact Proof08.prefix_25_7
    · exact Proof08.prefix_26_7
    · exact Proof08.prefix_27_7
    · exact Proof08.prefix_28_7
    · exact Proof08.prefix_29_7
  · have high:b ≤ 25:=hb
    have low:10 ≤ b:=by
      change 9 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_10_8
    · exact Proof08.prefix_11_8
    · exact Proof08.prefix_12_8
    · exact Proof08.prefix_13_8
    · exact Proof08.prefix_14_8
    · exact Proof08.prefix_15_8
    · exact Proof08.prefix_16_8
    · exact Proof08.prefix_17_8
    · exact Proof08.prefix_18_8
    · exact Proof08.prefix_19_8
    · exact Proof08.prefix_20_8
    · exact Proof08.prefix_21_8
    · exact Proof08.prefix_22_8
    · exact Proof08.prefix_23_8
    · exact Proof08.prefix_24_8
    · exact Proof08.prefix_25_8
  · have high:b ≤ 21:=hb
    have low:3 ≤ b:=by
      change 0 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_3_9
    · exact Proof08.prefix_4_9
    · exact Proof08.prefix_5_9
    · exact Proof08.prefix_6_9
    · exact Proof08.prefix_7_9
    · exact Proof08.prefix_8_9
    · exact Proof08.prefix_9_9
    · exact Proof08.prefix_10_9
    · exact Proof08.prefix_11_9
    · exact Proof08.prefix_12_9
    · exact Proof08.prefix_13_9
    · exact Proof08.prefix_14_9
    · exact Proof08.prefix_15_9
    · exact Proof08.prefix_16_9
    · exact Proof08.prefix_17_9
    · exact Proof08.prefix_18_9
    · exact Proof08.prefix_19_9
    · exact Proof08.prefix_20_9
    · exact Proof08.prefix_21_9
  · have high:b ≤ 15:=hb
    have low:4 ≤ b:=by
      change 0 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_4_10
    · exact Proof08.prefix_5_10
    · exact Proof08.prefix_6_10
    · exact Proof08.prefix_7_10
    · exact Proof08.prefix_8_10
    · exact Proof08.prefix_9_10
    · exact Proof08.prefix_10_10
    · exact Proof08.prefix_11_10
    · exact Proof08.prefix_12_10
    · exact Proof08.prefix_13_10
    · exact Proof08.prefix_14_10
    · exact Proof08.prefix_15_10
  · have high:b ≤ 8:=hb
    have low:4 ≤ b:=by
      change 0 < b at hl
      omega
    interval_cases b
    · exact Proof08.prefix_4_11
    · exact Proof08.prefix_5_11
    · exact Proof08.prefix_6_11
    · exact Proof08.prefix_7_11
    · exact Proof08.prefix_8_11

theorem prefix_head_price (D:Proof07.Retained hm) (full:H.Full)
    (branches: ∀ P ∈ D.T,Branch w P) (avoid: ∀ P ∈ D.T,H.product ∉ P)
    (ht:1 ≤ (shape4 H.product).t)
    (hl:modestLast (shape4 H.product).j < (shape4 H.product).b) :
    D.paid.card ≤ Part27.combinedBudget - charge H:=by
  have state:=head_state H
  obtain ⟨hj,hu,hi,hb⟩:=Or.resolve_left state (by
    rintro ⟨h,_⟩
    rw [h] at hl
    exact (Nat.not_lt_zero _ hl))
  obtain ⟨n,short,guard,cert⟩:=expensive hj hu hi hb hl
  have test:=prefix_test (z:=shape4 H.product) guard cert rfl rfl (head_third H hj) (head_weight H)
  have strategy:Strategy H branches (fun P => (D.bin P).card)
      (Part27.combinedBudget - charge H):=
    Or.inr (Or.inr ⟨ht,D.free,n,short,Or.inl (cut D full avoid test)⟩)
  rw [D.paid_card]
  exact strategy.bound avoid D.mixed

end
end Koala6979.Solve12
