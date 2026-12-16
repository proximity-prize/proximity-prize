import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.ShiftedInterface
import ProximityPrize.SubmissionLower.DynamicCharge
import ProximityPrize.SubmissionLower.GuardKeys

section Pack
/-! A larger actual head can reuse the price of any smaller certified head. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Koala6979.Solve12
noncomputable section
open K1_13 (Shape InBox)
open Proof08 (Certified LowCertified certifiedDelay)
open Part41 (residual)

private theorem cert_grow {u v : ℕ} (x : Shape) (h : u ≤ v) :
    certifiedDelay x.b x.j u ≤ certifiedDelay x.b x.j v := by
  unfold certifiedDelay Proof08.delay
  exact max_le_max (max_le_max le_rfl (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _)) _)) le_rfl

theorem priced_grow {b j l cap : ℕ} {z : Shape} (r : Shape)
    (cert : Certified (Proof08.pref b j r.b r.j r.t l) ∧ LowCertified (Proof08.pref b j r.b r.j r.t l))
    (hbr : r.b < K1.p) (hb : b ≤ z.b) (hj : j ≤ z.j) (ht : Part28.third b j ≤ z.t)
    (hz : b+5*j ≤ 74) (hle : l ≤ cap) : PrefixTest z r cap := by
  let w : Shape := ⟨b,j,Part28.third b j⟩
  have paid := priced88 (z:=w) r cert hbr le_rfl le_rfl le_rfl (hz.trans (by decide)) hle
  refine ⟨hbr,?_⟩
  intro x hx
  obtain ⟨k,hp,hk⟩ := paid.2 x hx
  refine ⟨k,⟨hp.1,?_⟩,hk⟩
  intro pos
  rcases hp.2 pos with ⟨e,he,hd,hm⟩ | large
  · have mono : w.b + 5*w.j ≤ z.b + 5*z.j :=
      Nat.add_le_add hb (Nat.mul_le_mul_left 5 hj)
    have thin : InBox w z := ⟨hb,hj,ht⟩
    refine Or.inl ⟨e,he,hd.imp (fun h => h.trans (cert_grow x mono)) (fun h => h.grow thin),?_⟩
    have cut : InBox (residual z (e-14)) (residual w (e-14)) :=
      ⟨Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _,
        Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj) _,
        Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ht) _⟩
    have eq : InBox x x := ⟨le_rfl,le_rfl,le_rfl⟩
    exact (Nat.mul_le_mul_left 1 (enlarge89 pos ⟨hx.2.2.2.2,hx.2.2.2.1⟩ eq eq cut)).trans hm
  exact Or.inr large

end
end Koala6979.Solve12
#print axioms Koala6979.Solve12.priced_grow
end Pack

section Pack
/-! Payment alternatives for every reachable head shape and both delay intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip)
open Proof07 (dot Packing)
open Proof08 (Certified LowCertified pref)

/-- The early case is the whole product dividing at delay at most three. -/
inductive Route2421 (b j : ℕ) (early : Bool) (cap : ℕ) : Prop where
  | initial (hsize : b+5*j ≤ 74) (h : 261000000000000000 ≤ cap)
  | panel (hj : 3 ≤ j) (hsize : b+5*j ≤ 74) (fee : PanelFee b j cap)
  | packing (hb : 5 ≤ b) (hj : 6 ≤ j) (hv : 41 ≤ b+5*j) (hsize : b+5*j ≤ 74)
      (r v : Shape) (pack : Packing r v) (ok : Available85 v)
      (key : GuardKey b j 14 r.b r.j r.t) (hz : 0 < r.t)
      (hp : r.b < K1.p) (ht : r.t < K1.p)
      (fee : dot (raiseIndex v 300) (clip (residual ⟨b,j,1⟩ 405)) < 1920*300*416*(cap+1))
  | direct (hj : 3 ≤ j) (a i l : ℕ) (r : Shape)
      (cert : Certified (pref a i r.b r.j r.t l) ∧ LowCertified (pref a i r.b r.j r.t l))
      (d : ℕ) (allowed : d = 14 ∨ d = 3 ∧ early = true)
      (key : GuardKey b j d r.b r.j r.t)
      (bounds : a ≤ b ∧ i ≤ j ∧ Part28.third a i ≤ Part28.third b j ∧
        a+5*i ≤ 74 ∧ r.b < K1.p ∧ 0 < r.t ∧ l ≤ cap)
  | exhausted (hj : 3 ≤ j) (he : early = true) (key : GuardKey b j 3 0 0 0)

def Settled2421 (b j : ℕ) (early : Bool) : Prop :=
  price b j ≤ Part27.combinedBudget ∧
    Route2421 b j early (Part27.combinedBudget - if early then price b j else reduced b j)

end
end Koala6979.Solve12
end Pack
