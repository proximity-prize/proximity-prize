import ProximityPrize.SubmissionLower.PairTier90
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid
import ProximityPrize.SubmissionLower.Band78_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band78A1_RescueSrc

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6978.Band78A1.RescuePlans

open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.RescueSpecsCore (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Koala6978.Band78A1.Helper5 (helperBank helperReserve helperCutoff helperSub)
open Koala6978.Band78A1.PairBanks (bankW90 bankD90 resWDeep resDDeep)
open Koala6978.Band78A1.RescueSrc (numSolo soloBank soloRes)
open scoped Classical

abbrev envShape : Shape := ⟨2978, 4145, 900, 491000⟩

inductive StageId where
  | h0 (k : Fin 5)
  | hR (k : Fin 5)
  | wd
  | dd
  | solo (idx : Fin numSolo)
  deriving DecidableEq

def stageOfId (a : ℕ) : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .wd => (bankW90 a, resWDeep)
  | .dd => (bankD90 a, resDDeep)
  | .solo idx => (soloBank idx, soloRes idx)

structure EarlyEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  stop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ
  lossCap : ℕ
  ptCap : ℕ
  fee : ℕ
  c0 : ℕ
  c1 : ℕ
  eStop : ℕ
  vStop : ℕ
  totalCap : ℕ

structure NormalEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ
  lossCap : ℕ
  ptCap : ℕ
  fee : ℕ
  eStop : ℕ
  vStop : ℕ

def EarlyEntry.toSpec (e : EarlyEntry) : EarlySpec :=
  { stages := e.ids.map (stageOfId e.a), a := e.a, s := e.s, stop := e.stop,
    fee := e.fee, lossCap := e.lossCap, ptCap := e.ptCap,
    c0 := e.c0, c1 := e.c1, eStop := e.eStop, vStop := e.vStop,
    totalCap := e.totalCap, τNum := e.τNum, τDen := e.τDen,
    scaleNum := e.scaleNum, scaleDen := e.scaleDen }

def NormalEntry.toSpec (e : NormalEntry) : NormalSpec :=
  { stages := e.ids.map (stageOfId e.a), a := e.a, s := e.s,
    fee := e.fee, lossCap := e.lossCap, ptCap := e.ptCap,
    eStop := e.eStop, vStop := e.vStop, τNum := e.τNum, τDen := e.τDen,
    scaleNum := e.scaleNum, scaleDen := e.scaleDen }

def EarlyEntry.ok (e : EarlyEntry) : Bool := e.toSpec.ok 2415 2659
def NormalEntry.ok (e : NormalEntry) : Bool := e.toSpec.ok 2415 2659 envShape

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (hav : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179516 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  have hle1 : Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h) :=
    KoalaRect.rectEvaluated_le Crt word _ _ _ hQ
  have hcut : helperCutoff k h ≤ Lower6960.HelperSource.cutoffCount (helperBank k).shape 179516 h 0 - 1 := by
    unfold helperCutoff Lower6960.HelperSource.cutoffCount; omega
  exact ⟨Q, evaluated_mono Crt word rfl rfl rfl le_rfl hcut hle1, hnd⟩

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (hav : ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179516 h (helperReserve k) - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  exact ⟨Q, KoalaRect.rectEvaluated_le Crt word _ _ _ hQ, hnd⟩

theorem early_card_of_entry {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (e : EarlyEntry) (hok : e.ok = true)
    (hjd2 : 2 ≤ jetDegree G) (hjd : jetDegree G ≤ e.a) (hsd : seedDegree G ≤ e.s)
    (hrows : ∀ sid ∈ e.ids,
      ∃ Q ∈ evaluated Crt (word M) (stageOfId e.a sid).1.shape (Lower6960.HelperSource.cutoffCount (stageOfId e.a sid).1.shape 179516 M.overhead.toNat (stageOfId e.a sid).2 - 1), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ e.totalCap := by
  refine early_card_of_spec (by decide) F Crt e.toSpec hok (by omega) hi noPole residues prime slope hjd2 hjd hsd ?_
  intro st hst
  obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
  exact hrows sid hsid

theorem normal_piece_of_entry {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2415 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2659)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (e : NormalEntry) (hok : e.ok = true)
    (hjd2 : 2 ≤ jetDegree G) (hjd : jetDegree G ≤ e.a) (hsd : seedDegree G ≤ e.s)
    (hrows : ∀ sid ∈ e.ids,
      ∃ Q ∈ evaluated Crt (word M) (stageOfId e.a sid).1.shape (Lower6960.HelperSource.cutoffCount (stageOfId e.a sid).1.shape 179516 M.overhead.toNat (stageOfId e.a sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt envShape (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) e.fee e.eStop e.vStop) := by
  refine normal_piece_of_spec (by decide : envShape.J ≤ envShape.B) (by decide) F Crt e.toSpec hok (by omega) hi noPole residues prime slope hjd hsd ?_
  intro st hst
  obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
  exact hrows sid hsid

end Koala6978.Band78A1.RescuePlans
