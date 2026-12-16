import ProximityPrize.SubmissionLower.Partner88
import ProximityPrize.SubmissionLower.Boost88
import ProximityPrize.SubmissionLower.Band78A1_RescuePlansCore
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Partner88
open Polynomial Finset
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
open scoped Classical

abbrev Available {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (G : Jet) (mask : ℕ) :=
  ∀ j : Fin 5, bit mask j.val = true → ∃ Q ∈ helperSub Crt w j, ¬ G ∣ Q

def Rule (p : Reward) (st : P1_7.Bank × ℕ) : Prop :=
  ∀ {h : ℕ}, 2404 ≤ h → h ≤ 2599 → ∀ {D : PoleData h} (Crt : CRTLift D) (w : K1.I → L)
    {G H : Jet} {k : Fin 5}, k.val = p.k → Witness Crt w G H k →
    (p.deep = true → IsDeep (jetDegree H) (seedDegree H)) →
    p.a ≤ jetDegree G → p.l ≤ seedDegree G → Available Crt w G p.am → Can Crt w G st

theorem hfirst (p : Reward) (k : Fin 5) (m : bit p.am k.val = true) : Rule p (helperBank k,0) := by
  intro h lo hi D Ct w G H j eq E dp ja sa av
  exact RescuePlans.avoids_helper_res0 (hi.trans (by decide)) Ct w k (av k m)

theorem hpaid (p : Reward) (k : Fin 5) (m : bit p.am k.val = true) : Rule p (helperBank k,helperReserve k) := by
  intro h lo hi D Ct w G H j eq E dp ja sa av
  exact RescuePlans.avoids_helper_resR Ct w k (av k m)

theorem hc (p : Reward) {k : Fin 5} {d : Bool} {a s : ℕ} {b : P1_7.Bank} {r : ℕ}
    (cut : Safe k d a s b r) (hk : k.val = p.k) (hd : d = true → p.deep = true)
    (hj : a ≤ p.a) (hs : s ≤ p.l) : Rule p (b,r) := by
  intro h lo hi D Ct w G H j eq E dp ja sa av
  obtain rfl : j = k := Fin.ext (eq.trans hk.symm)
  exact cut lo hi Ct w E (fun v => dp (hd v)) (hj.trans ja) (hs.trans sa)

def plan (p : Reward) (stages : List (P1_7.Bank × ℕ)) (n m loss pts : ℕ) : NormalSpec :=
  ⟨stages,p.a,p.h,p.price.f,loss,pts,p.price.e,p.price.v,n,m,1,1⟩

def Good (p : Reward) : Prop :=
  p.k < 5 ∧ ∃ (stages : List (P1_7.Bank × ℕ)) (n m loss pts : ℕ),
    (plan p stages n m loss pts).ok 2404 2599 envShape = true ∧ ∀ st ∈ stages, Rule p st

theorem checked (p : Reward) (stages : List (P1_7.Bank × ℕ)) (n m loss pts : ℕ)
    (ok : (plan p stages n m loss pts).ok 2404 2599 envShape = true)
    (hk : p.k < 5) (all : ∀ st ∈ stages, Rule p st) : Good p := ⟨hk, stages,n,m,loss,pts,ok,all⟩

theorem prepend {p : Reward} {x : P1_7.Bank × ℕ} {xs : List (P1_7.Bank × ℕ)}
    (hx : Rule p x) (hxs : ∀ st ∈ xs, Rule p st) : ∀ st ∈ x :: xs, Rule p st := by
  intro st hs
  rcases List.mem_cons.mp hs with eq|hin
  · rwa [eq]
  · exact hxs st hin

def Valid : Index → Prop
 | .leaf p => Good p
 | .fork _ l r => Valid l ∧ Valid r

theorem good_get {i : Index} (h : Valid i) (n : ℕ) : Good (i.get n) := by
  induction i with
  | leaf => exact h
  | fork v l r hl hr =>
    rw [Index.get]
    rw [Valid] at h
    cases Nat.ble n v
    · exact hr h.2
    · exact hl h.1

end Koala6978.Band78A1.Partner88
