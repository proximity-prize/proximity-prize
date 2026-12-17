import ProximityPrize.SubmissionLower.Reward94Group00
import ProximityPrize.SubmissionLower.Reward94Group01
import ProximityPrize.SubmissionLower.Reward94Group02
import ProximityPrize.SubmissionLower.Reward94Group03
import ProximityPrize.SubmissionLower.Reward94Group04
import ProximityPrize.SubmissionLower.Reward94Group05
import ProximityPrize.SubmissionLower.Boost88Sound

section MergedReward88Done
set_option autoImplicit false
set_option maxRecDepth 30000
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Koala6978.Band78A1.Partner88
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
open Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helperSub)
open HelperForbid (IsDeep)
open scoped Classical

theorem verified : Valid index88 := ⟨⟨⟨⟨⟨val0,⟨val16,val32⟩⟩,⟨⟨val48,val64⟩,⟨val80,val96⟩⟩⟩,⟨⟨⟨val112,val128⟩,⟨val144,val160⟩⟩,⟨⟨val176,val192⟩,⟨val208,val224⟩⟩⟩⟩,⟨⟨⟨val240,⟨val256,val272⟩⟩,⟨⟨val288,val304⟩,⟨val320,val336⟩⟩⟩,⟨⟨⟨val352,val368⟩,⟨val384,val400⟩⟩,⟨⟨val416,val432⟩,⟨val448,val464⟩⟩⟩⟩⟩,⟨⟨⟨⟨val480,⟨val496,val512⟩⟩,⟨⟨val528,val544⟩,⟨val560,val576⟩⟩⟩,⟨⟨⟨val592,val608⟩,⟨val624,val640⟩⟩,⟨⟨val656,val672⟩,⟨val688,val704⟩⟩⟩⟩,⟨⟨⟨⟨val720,val736⟩,⟨val752,val768⟩⟩,⟨⟨val784,val800⟩,⟨val816,val832⟩⟩⟩,⟨⟨⟨val848,val864⟩,⟨val880,val896⟩⟩,⟨⟨val912,val928⟩,⟨val944,val960⟩⟩⟩⟩⟩⟩

end
end Koala6978.Band78A1.Partner88

end MergedReward88Done

section MergedBoost88Apply
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Partner88
noncomputable section
open Finset Polynomial
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1 (K I)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.RescueSpecsCore (NormalSpec normal_piece_of_spec)
open Helper5 (helperBank helperReserve helperSub)
open HelperForbid (IsDeep)
open RescuePlans (envShape)
open Koala6978.Band78.CaseI2Core
open scoped Classical

variable {u del} {M : Model u del} {Γ : Finset K}

def Partners {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (G : Jet) (sm dp am : ℕ) : Prop :=
  ∀ k : Fin 5, bit sm k.val = true → bit am k.val = true →
    ∃ H, Nonempty (Witness Crt w G H k) ∧ (bit dp k.val = true → IsDeep (jetDegree H) (seedDegree H))

theorem offered {sm dp am : ℕ} {v : FastIvl} {r : Reward} (e : offer sm dp am v = some r) :
    Good r ∧ r.am = am ∧ r.a = v.a ∧ r.l = v.slo ∧ v.shi ≤ r.h ∧
    bit sm r.k = true ∧ bit am r.k = true ∧ (r.deep = true → bit dp r.k = true) := by
  unfold offer at e
  dsimp only at e
  generalize he : index88.get _ = p at e
  cases hh : permit sm dp am v p <;> simp only [hh, Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at e
  subst r
  refine ⟨?_, ?_⟩
  · rw [← he]; exact good_get verified _
  unfold permit at hh
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true'] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,_⟩,h6⟩,h7⟩,h8⟩
  exact ⟨h1,h2,h3,h4,h6,h7,fun h => h8.resolve_left (by simp [h])⟩

abbrev Paid (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (G : Jet) (b : Box) : Prop :=
  Nonempty (NormalPiece F Crt envShape
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) b.f b.e b.v)

abbrev Both (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (G : Jet) (b : BoxPair) : Prop :=
  Paid F Crt G b.b1 ∧ (b.h2 = true → Paid F Crt G b.b2)

theorem improve (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    {sm dp am : ℕ} (av : Available Crt (word M) G am) (ps : Partners Crt (word M) G sm dp am)
    (v : FastIvl) (hd : v.a = jetDegree G) (hs : v.slo ≤ seedDegree G)
    (hu : seedDegree G ≤ v.shi) (gw gd : Bool)
    (base : Both F Crt G (pickIvl4 gw gd v)) :
    Both F Crt G (pickIvl4 gw gd (boost sm dp am v)) := by
  cases gw
  case true => cases gd <;> exact base
  cases gd
  case true => exact base
  change Both F Crt G (replacePrice v.b00 (offer sm dp am v))
  cases eq : offer sm dp am v with
  | none => exact base
  | some p =>
    obtain ⟨⟨hlt,ys,n,m,loss,pts,ok,all⟩,e1,e2,e3,e4,h1,h2,h3⟩ := offered eq
    obtain ⟨H,⟨W⟩,deep⟩ := ps ⟨p.k,hlt⟩ h1 h2
    refine ⟨base.1, fun _ => ?_⟩
    have haj : p.a = jetDegree G := e2.trans hd
    have hsl : p.l ≤ seedDegree G := e3.trans_le hs
    have hav : Available Crt (word M) G p.am := by rwa [e1]
    exact normal_piece_of_spec (by decide : envShape.J ≤ envShape.B) (by decide : 2703 ≤ 2703)
      F Crt (plan p ys n m loss pts) ok lo hi noPole residues prime slope haj.symm.le (hu.trans e4)
      (fun st hm => all st hm lo hi Crt (word M) rfl W (fun h => deep (h3 h)) haj.le hsl hav)

end
end Koala6978.Band78A1.Partner88


end MergedBoost88Apply
