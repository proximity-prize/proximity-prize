import ProximityPrize.SubmissionLower.TailEnd7049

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


variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop} {b : Boundary}

lemma walk (e : AllOrders σ R A J) (sl : Slope A J) (f : Factors P)
    (hs : S ⊆ f.s) (hpos : ∀ p ∈ S, proper p)
    (lots : Lots A J xs (fun p => p ∈ S → prop p)) (closed : Closure A J prop b)
    (hc : Chamber4 x.1) (hb : leClass4 (volume S) x)
    (ok : tailOK R b xs x) (s : Rate) :
    ∑ p ∈ S, toll σ A J p ≤ fee s (volume S) + tailFee R b xs s x := by
  induction xs generalizing x S s with
  | nil =>
    rw [tailOK] at ok
    rw [tailFee]
    by_cases hu : x.1.2.2.1 = 0
    · rw [if_pos hu] at ok ⊢
      exact narrow_sum e sl (fun p hp => f.irr p (hs hp)) hpos hb hu ok s
    rw [if_neg hu] at ok ⊢
    rw [Lots] at lots
    exact finish_sum e sl (fun p hp => f.irr p (hs hp)) hpos
      (fun p hp q hq => f.sep p (hs hp) q (hs hq)) lots closed hc hb ok s
  | cons a xs ih =>
    rw [tailOK] at ok
    rw [tailFee]
    by_cases hu : x.1.2.2.1 = 0
    · rw [if_pos hu] at ok ⊢
      exact narrow_sum e sl (fun p hp => f.irr p (hs hp)) hpos hb hu ok s
    rw [if_neg hu] at ok ⊢
    rw [Lots] at lots
    obtain ⟨q,hq,hl⟩ := lots
    let T := S.filter fun p => p ^ a.num ∣ q
    let r := R.rates x a.cap
    let L := toll σ A J
    have ht : T ⊆ S := Finset.filter_subset _ _
    have ne : ∀ p ∈ S, p ≠ 0 := fun p hp => (f.irr p (hs hp)).ne_zero
    have hq' (p) (hp : p ∈ T) : p ^ a.num ∣ q := (Finset.mem_filter.mp hp).2
    have hp' : ∀ p ∈ S \ T, L p ≤ fee r (exactClass4 p) := by
      intro p hp
      obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hp
      exact row_fee e (f.irr p (hs h)) (hpos p h) hc ok.1
        (leClass4_trans (vol_single ne h) hb) hq ok.2.1
        (fun hd => hn (Finset.mem_filter.mpr ⟨h,hd⟩))
    have hstep := advance L S T ht s r hp' ne hb
    have hb' := size_next f hs hb hq ht hq'
    have hl' : Lots A J xs (fun p => p ∈ T → prop p) :=
      hl.mono (Finset.Subset.refl _) (fun p hh hp => hh (hq' p hp) (ht hp))
    have hrec := ih (ht.trans hs) (fun p hp => hpos p (ht hp)) hl' (trim_ch _) hb' ok.2.2 (topRate s r)
    change (∑ p ∈ S, L p) + fee (topRate s r) (volume T) ≤
      (∑ p ∈ T, L p) + fee s (volume S) + over s r x at hstep
    change (∑ p ∈ T, L p) ≤ fee (topRate s r) (volume T) +
      tailFee R b xs (topRate s r) (nextBox x a) at hrec
    change (∑ p ∈ S, L p) ≤ fee s (volume S) +
      (over s r x + tailFee R b xs (topRate s r) (nextBox x a))
    omega


end
end Koala7049
