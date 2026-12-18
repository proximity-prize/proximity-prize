import ProximityPrize.SubmissionLower.CrowdBase85
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}

theorem jbound85 (f:Jets F) : (shape4 f).j ≤ 3*(shape4 f).b:=by
  change f.support.sup (fun v=>Finsupp.weight (fun i:Fin 4 => i.val) v) ≤ 3*f.totalDegree
  apply Finset.sup_le
  intro m hm
  have hb:m.sum (fun _ x=>x) ≤ f.totalDegree:=
    Finset.le_sup (f:=fun v=>v.sum (fun _ x=>x)) hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at hb
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,smul_eq_mul,mul_zero,zero_add]
  change m 1*1+m 2*2+m 3*3 ≤ 3*f.totalDegree
  omega

theorem has456_85 (hcard:J.card=supportSize)
    (hl:Losses (ranks D J) 456)
    (hs:∃ t, SM85 - 3*supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W∈layer D J 456, W ≠ 0:=by
  by_contra! h
  have he:layer D J 456 = ⊥:=eq_bot_iff.mpr h
  have h0:(ranks D J) 456 = 0:=by rw [ranks,he,finrank_bot]
  refine test_bad85 (c:=ranks D J) (k:=456) (z:=0) (s:=1) (ranks_anti D J)
    ((ranks_zero D J).trans hcard) hl hs (fun _ _ => le_rfl) ?_
  simp only [test85, Nat.zero_mul, Nat.add_zero, h0, sum85]
  decide

theorem chart456_85 [CharP F K1.p] (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 456)
    (hs:∃ t, SM85 - 3*supportSize ≤ prefixMass (ranks D J) t) :
    Chart85 D ⟨141,61,18⟩:=by
  obtain ⟨W,hw,hn⟩:=has456_85 D hcard hl hs
  have hbox:InBox (shape4 W) bank:=mem_box4Submodule_iff.mp (layer_box D hb 456 hw)
  have he:blockBox bank (mult85 456) = ⟨141,61,18⟩:=by rfl
  rw [←he]
  exact common_block D hht (by decide : 2*K1.p ≤ 456*mult85 456)
    hn ((mem_layer D).mp hw).2 hbox

theorem factor_small85 (hb:BankColumns J)
    (hw:∃ W∈layer D J 456, W ≠ 0) {u:ℕ} (hu:u ≤ 379) {f:Jets F}
    (hcommon:∀ W∈layer D J u,f∣W) : f.totalDegree < K1.p:=by
  obtain ⟨W,hw,hne⟩:=hw
  obtain ⟨Q,hq⟩:=hcommon W (layer_anti D J (show u ≤ 456 by omega) hw)
  have hh:=(mem_box4Submodule_iff.mp (layer_box D hb 456 hw)).1
  have hh':W.totalDegree ≤ 32160:=hh
  have hp:32160 < K1.p:=by decide
  rw [hq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul (hq ▸ hne))
    (right_ne_zero_of_mul (hq ▸ hne))] at hh'
  omega
end
end Koala6979.Part41

