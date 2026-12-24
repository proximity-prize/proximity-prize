import ProximityPrize.SubmissionLower.BookShellCascade7066
import ProximityPrize.SubmissionLower.BookShellSemantic7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.ShellProof
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Fast Range Rise Tight RisePersistent
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7054.Layer
open Koala7054.Layer.Persistent (norm)
open Koala7054.Layer.Persistent.Shell
open Koala7000.IsolatedJet22J (p7000)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open K1 (K)

variable {u₀ δ} {M : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M Γ}
  {lo hi N i j k : ℕ} {a b : Sheet} {ss : List Frame}

/-- Each page has a separate receipt for windows ending at that page and
    for windows passing through it. The contact evidence is shared. -/
def Certified (lo hi N : ℕ) (a : Sheet) (ss : List Frame) (k : ℕ) :=
  ∀ {u δ} {M : P1.ModelAt 35619 u δ} {Γ : Finset K} (P : P1.FamilyAt 178798 M Γ),
    IsolatedJet22JSpec7014 → Interval M lo hi → N < Γ.card →
    ∀ W, W < p7000 → Settled M P a.d.a W a.parcel ss k

theorem last_page (ha : Valid a lo hi N) (ht : Tabs a.parcel a.volume ss i j)
    (h : nextFrames ss = []) : Certified lo hi N a ss (i+j) := by
  intro _ _ _ _ P rule hm hn _ he
  exact tabs_end he (ha.result (P:=P) rule hm hn).1 ha.volume ht h

theorem next_page (ha : Valid a lo hi N) (ht : Tabs a.parcel a.volume ss i j)
    (hc : Certified lo hi N b (nextFrames ss) k) (hb : b.d.a = a.d.a)
    (hnest : nested a b = true) : Certified lo hi N a ss (i+j+k) := by
  intro _ _ _ _ P rule hm hn W he
  have h := hc P rule hm hn W he
  rw [hb] at h
  exact tabs_next he (ha.result (P:=P) rule hm hn).1 ha.volume ht (nested_sound ha hnest) h

def planOK (a : Sheet) (hi : ℕ) (ss : List Frame) (k : ℕ) :=
  let Q := a.d.grid.S*178798 + hi*(a.d.grid.D+a.d.grid.w)
  decide (Q < p7000) && scheduleOK a.parcel.w Q 0 ss &&
    decide (k ≤ 1000*24*a.d.grid.C.count.toNat*a.d.lower*1000000^3)

theorem adaptive (ha : Valid a lo hi N) (hs : Certified lo hi N a ss k)
    (hok : planOK a hi ss k = true) : Works lo hi N := by
  simp only [planOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨hq,hw⟩,hk⟩ := hok
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  obtain ⟨fa,hpay⟩ := ha.result (P:=P) rule hm hn
  have hW := Nat.add_le_add_left
    (Nat.mul_le_mul_right (a.d.grid.D+a.d.grid.w) hm.top) (a.d.grid.S*178798)
  rw [←ha.grid.board,←card_eq ha.grid.shape,table_count,Int.toNat_natCast] at hk
  exact cascade fa hW hq hw (hs P rule hm hn _ (hW.trans_lt hq)) hk hpay

end
end Koala7054.Columns.ShellProof
