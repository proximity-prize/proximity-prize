import ProximityPrize.SubmissionLower.CrowdStep85
import ProximityPrize.SubmissionLower.CrowdCells85_306
import ProximityPrize.SubmissionLower.CrowdCells85_329
import ProximityPrize.SubmissionLower.CrowdCells85_339
import ProximityPrize.SubmissionLower.CrowdCells85_344
import ProximityPrize.SubmissionLower.CrowdCells85_348
import ProximityPrize.SubmissionLower.CrowdCells85_351
import ProximityPrize.SubmissionLower.CrowdCells85_353
import ProximityPrize.SubmissionLower.CrowdCells85_355
import ProximityPrize.SubmissionLower.CrowdCells85_358
import ProximityPrize.SubmissionLower.CrowdCells85_362
import ProximityPrize.SubmissionLower.CrowdCells85_366
import ProximityPrize.SubmissionLower.CrowdCells85_373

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

private theorem top85 (f:Jets F) : 3*(shape4 f).t ≤ (shape4 f).j:=by
  have hh:f.degreeOf 3 ≤ (shape4 f).j / 3:=by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have ht:Finsupp.weight (fun i:Fin 4 => i.val) m ≤ (shape4 f).j:=
      Finset.le_sup (f:=fun v => Finsupp.weight (fun i:Fin 4 => i.val) v) hm
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four] at ht
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,smul_eq_mul,mul_zero,zero_add] at ht
    change m 1*1+m 2*2+m 3*3 ≤ (shape4 f).j at ht
    omega
  change 3*f.degreeOf 3 ≤ _
  omega

theorem chartCrowd85 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 456)
    (hs:∃ t, SM85 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u m:ℕ} {r:Shape} (hplan:Plan85 m u r) (hu:u ≤ 379) {f:Jets F}
    (hf:Irreducible f) (hbig:m ≤ (shape4 f).b +5*(shape4 f).j)
    (hcommon:∀ W∈layer D J u,f∣W) : Chart85 D r:=by
  by_contra hno
  have hw:=has456_85 D hcard hl hs
  have hp:=factor_small85 D hb hw hu hcommon
  have hforce:=forced_power D hd hb hf hp hcommon
  let j:=(shape4 f).j
  have hb':minB85 m j ≤ (shape4 f).b:=by
    have hh:=jbound85 f
    unfold minB85 j
    omega
  have hcap:∀ k,0 < k → ranks D J k ≤ cost85 m u r j k:=by
    intro k hk
    have ha:2*K1.p ≤ k * mult85 k:=(Nat.lt_mul_div_succ _ hk).le
    obtain ⟨cb,hc⟩:=box_ok85 r k
    have hnone:=none85 D (J:=J) hht k _ ha _ r hc hno
    unfold cost85
    dsimp only
    split
    · rename_i h
      have hz:layer D J k = ⊥:=by
        apply eq_bot_iff.mpr
        intro W hW
        have hbox:=mem_box4Submodule_iff.mp (layer_box D hb k hW)
        exact hnone W hW ⟨hbox.1.trans h.1,hbox.2.1.trans h.2.1,hbox.2.2.trans h.2.2⟩
      rw [ranks,hz,finrank_bot]
    · refine le_min (simplexRelax85 D hb k _ f hf.ne_zero (hforce k) _ hb') ?_
      exact occupancyRelax85 D hb k _ f hf.ne_zero (hforce k) _ hnone cb _ j hb'
        rfl (top85 f)
  have hc:=ranks_anti D J
  have h0:=(ranks_zero D J).trans hcard
  by_cases hj:j ≤ 178
  · obtain ⟨⟨k,s,z⟩,h⟩:=hplan j hj
    exact test_bad85 (k:=k) (s:=s) (z:=z) hc h0 hl hs hcap h
  · have hi:13920 < (456+1-u)*j:=by
      have hh:=Nat.mul_le_mul (show 78 ≤ 456+1-u by omega) (show 179 ≤ j by omega)
      omega
    have hz:cost85 m u r j 456 = 0:=by
      unfold cost85
      dsimp only
      split
      · rfl
      · have ho:outer85 ⟨minB85 m j,j,0⟩ (456+1-u) = 0:=
          ite_eq_left (Or.inr (Or.inl hi))
        rw [ho,Nat.zero_sub,Nat.min_zero]
    refine test_bad85 (k:=456) (z:=0) (s:=1) hc h0 hl hs hcap ?_
    simp only [test85, Nat.zero_mul, Nat.add_zero, hz, sum85]
    decide
end
end Koala6979.Part41

