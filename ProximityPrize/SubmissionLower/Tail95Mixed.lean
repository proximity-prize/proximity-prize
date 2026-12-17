import ProximityPrize.SubmissionLower.Tail95Fees
import ProximityPrize.SubmissionLower.Support95
import ProximityPrize.SubmissionLower.Jet91Consume

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Proof07.Retained
noncomputable section
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b
open Part41 (mass through mem_through)
open Part19 (Messages6979)
open K1 (K)
open Finset
open scoped Classical
open Jet91 (caps delta)
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable (D:Retained hm)

theorem mixed95 {f q:GenJets} (hf:Irreducible f) (ht:0<(shape4 f).t)
    (hp:(shape4 f).t<K1.p) (h:Tail95.Hot (shape4 f).b (shape4 f).j)
    (hq:q≠0) (hrel:IsRelPrime f q)
    {B J:ℕ} (hj:J≤B) (hb:(shape4 q).b≤B) (hi:(shape4 q).j≤J) :
    1920 * (∑ i∈through D.data f,D.data.v i f * D.data.v i q * D.data.w i) ≤
      Tail95.bill (shape4 f).b (shape4 f).j B J:=by
  let S:=through D.data f
  have hS:S⊆D.T:=fun _ hi=>((mem_through D.data).mp hi).1
  let c:Shape:=if (shape4 f).j=13 then ⟨13,13,4⟩ else ⟨(shape4 f).b,max (shape4 f).j 11,max (shape4 f).t 2⟩
  let r:Shape:=⟨B,J,(shape4 q).t⟩
  obtain ⟨hb₀,hb₁,hj₀,hj₁,_⟩:=Tail95.limits h
  have hr:InBox (shape4 q) r:=⟨hb,hi,le_rfl⟩
  have he:3*(shape4 f).t≤(shape4 f).j:=(index_range f).2
  have alt:((shape4 f).j=13 ∧ (shape4 f).b≤13) ∨ ((shape4 f).j≤12 ∧ 13≤(shape4 f).b):=by
    unfold Tail95.Hot at h
    omega
  have hc:InBox (shape4 f) c:=by unfold c InBox; split <;> dsimp <;> omega
  have cb:c.j≤c.b:=by unfold c;split <;> dsimp <;> omega
  have ct:2≤c.t:=by unfold c;split <;> dsimp <;> omega
  have cj:3*c.t≤c.j:=by unfold c;split <;> dsimp <;> omega
  have hbudget:1920*Cycle95.degree (Jet91.forms95 (delta c) 1 (caps c c r)) ⊥ Finset.univ ≤
      (Tail95.bill (shape4 f).b (shape4 f).j B J:ℚ):=by
    unfold Tail95.bill
    by_cases h13:(shape4 f).j=13
    · unfold c; rw [if_pos h13, if_pos h13]; exact Jet91.budget97 r hj
    have hc':c=⟨(shape4 f).b,max (shape4 f).j 11,max (shape4 f).t 2⟩:=if_neg h13
    have hb':13≤c.b:=by rw [hc'];dsimp;omega
    rw [if_neg h13]
    split
    · exact Jet91.budget95 c r hb' (by rw [hc'];dsimp;omega) ct (by rw [hc'];dsimp;omega) hj |>.trans (by rw [hc'])
    · exact Jet91.budget95B c r hb' (by rw [hc'];dsimp;omega) ct (by rw [hc'];dsimp;omega) hj |>.trans (by rw [hc'])
  have hmem («Z» :Site) (hZ: «Z» ∈ S.image D.over):f ∈ «Z».comap genToGeo:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hS hP)]
    exact ((mem_through D.data).mp hP).2
  have hgood («Z» :Site) (hZ: «Z» ∈ S.image D.over) :
      Nonempty (GoodSurface79 hm «Z» (D.bin («Z».comap genToGeo))):=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hS hP)]
    exact ⟨D.good P (hS hP)⟩
  have hbnd:=bent_mixed_weighted_raw95 hm (S.image D.over) (fun «Z» => D.bin («Z».comap genToGeo))
    (fun «Z» hZ => Classical.choice (hgood «Z» hZ))
    c f hf ht hp hmem hc cb ct cj f q hf.ne_zero hq hrel c r hc hr _ hbudget Jet91.exists_support95
  rw [sum_image (D.over_inj.mono hS)] at hbnd
  refine le_trans ?_ hbnd
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun P hP => by rw [D.back P (hS hP)]; exact le_rfl
end
end Koala6979.Proof07.Retained

