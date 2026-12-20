import ProximityPrize.SubmissionLower.Probe7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

lemma multi_offer (ho : Offer M F B σ W.skI.g g W.h0.A W.h0.g (rowClass4 W.skI).1)
    (hw : Finds M F A B W f) (hle : f ≤ g) (h : 0 < multAt W.skI.g g) :
    Offer M F A (blend B σ hle h) W.skI.g f W.h0.A W.h0.g (rowClass4 W.skI).1 := by
  intro S hs
  by_cases hhit : ∃ γ ∈ A \ B, S ≤ pointKer4 (jetPoint M F γ)
  · obtain ⟨r,⟨_,hb,hbl,hn,hr,hd⟩,hh⟩ := hw S hs hhit
    refine ⟨r.A,r.g,1,hb,hbl,hn,hr,zero_le_one,le_rfl,?_,fun γ _ _ => (blend B σ hle h).bound γ,hh⟩
    rw [one_mul, floorV]
    exact add_le_add_left (Nat.cast_le.mpr hd) _
  have hmem : ∀ γ ∈ A, S ≤ pointKer4 (jetPoint M F γ) → γ ∈ B := by
    intro γ hγ hi
    exact by_contra fun hn => hhit ⟨γ,Finset.mem_sdiff.mpr ⟨hγ,hn⟩,hi⟩
  obtain ⟨r,k,w,h1,h2,h3,h4,hw0,hw1,hc,hw',H,hdeg,hcap,hproper,he⟩ := ho S hs
  have hq := part_bounds hle h
  refine ⟨r,k,partRate W.skI.g f g*w,h1,h2,h3,h4,mul_nonneg hq.1 hw0,
    mul_le_one₀ hq.2 hw0 hw1,?_,?_,H,hdeg,hcap,hproper,fun γ hγ ht => he γ (hmem γ hγ ht) ht⟩
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc hq.1).trans ?_
    change ((multAt W.skI.g f : ℚ) / multAt W.skI.g g) * _ ≤ _
    have hpos : (multAt W.skI.g g : ℚ) ≠ 0 := (Nat.cast_pos.mpr h).ne'
    rw [div_mul_eq_mul_div,div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hpos.symm),
      multAt_eq, multAt_eq]
    exact le_of_eq (by ring)
  · intro γ hγ ht
    have hz := hmem γ hγ ht
    change (if γ ∈ B then partRate W.skI.g f g * σ γ else 1) ≤ _
    rw [ite_eq_left hz]
    exact mul_le_mul_of_nonneg_left (hw' γ hz ht) hq.1

lemma cost_pass {s : Pass} (src : Supply M F A W) (hc : C ⊆ A) (hb : B ⊆ C)
    (sl : Slope C (kernels M F)) (lots : Lots C (kernels M F) xs prop)
    (closed : Closure C (kernels M F) prop b) (ok : s.ok W b xs f)
    (ho : Offer M F (failures M F A B W s) σ W.skI.g s.next W.h0.A W.h0.g (rowClass4 W.skI).1) :
    σ.total (failures M F A B W s) ≤ (s.price W b xs : ℚ) := by
  let T := failures M F A B W s
  have ht : T ⊆ C := (Finset.filter_subset _ _).trans hb
  have he := src.prices T (ht.trans hc) σ s.next ho
  have get (t) (hm : t ∈ s.tests) : ∃ q, Covers T (kernels M F) t.lot q ∧
      Origin T (kernels M F) (b7000 + W.hi) (smallCost (b7000 + W.hi) t.lot.cap) q := by
    obtain ⟨q,hq⟩ := src.tested t (ok.2.2.1 t hm).2
    exact ⟨q,⟨hq.1,hq.2.1,fun γ hγ => (Finset.mem_filter.mp hγ).2 t hm q hq⟩,
      hq.2.2.1.reduce (ht.trans hc) (dvd_refl _)⟩
  obtain ⟨q,hq,hq'⟩ := get _ List.mem_cons_self
  have aux (ts : List Probe) (hs : ∀ t ∈ ts, t ∈ s.tests) :
      Available T (kernels M F) (ts.map Probe.lot) := by
    intro y hy
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hy
    obtain ⟨p,hp,_⟩ := get t (hs t hm)
    exact ⟨p,hp⟩
  have ha := aux s.alt fun t h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hx := aux s.extra fun t h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  apply σ.bill_le.mp
  exact cross_layer he (sl.sub ht) hq hq' ok.2.2.2.1
    ((lots.mono (target := fun p => p ^ s.first.lot.num ∣ q → prop p) ht (fun p hp _ => hp)).prefix hx) (closed.sub ht) ha ok.2.2.2.2

end
end Koala7049
