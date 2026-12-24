import ProximityPrize.SubmissionLower.BookShellSemantic7065
import ProximityPrize.SubmissionLower.RankWindows7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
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

structure ValidRank (a : Sheet) (lo hi N : ℕ) : Prop where
  grid : Ready a.d.grid
  loss : GoodLoss a.d.grid a.loss
  price : FracPrice lo a.ss a.tt
  doors : doorsRank a.d lo hi a.ss a.tt a.ts
  fees : a.y.ready a.d hi = true
  fit : fitAllPlus a.d a.loss lo hi N a.ts = true
  edges : covers a.u a.ts a.y = true
  cut : a.cut ≤ a.y.pad

variable {u₀ δ} {M : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M Γ}
  {lo hi N k : ℕ} {a b c : Sheet}

lemma ValidRank.result (h : ValidRank a lo hi N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M lo hi) (hn : N < Γ.card) :
    Funded M P a.d.a a.parcel ∧
    Supply M P a.parcel.D a.parcel.w a.d.a
      (a.d.grid.S*178798+M.overhead.toNat*(a.d.grid.D+a.d.grid.w)) a.d.lower := by
  have h₀ := h.fit
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  have hs := doorsRank_sound h.doors (P:=P) rule hm h.price h.grid.shape hd hu hn
  obtain ⟨hc,hm'⟩ := Ticket.sound hd h.grid.shape h.fees
  have hl : norm a.cut ≤ norm a.y.pad :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h.cut) (by norm_num)
  refine ⟨?_,fundedPlus (safePlus_ok _ _ _ _ _ ha) he h.grid h.loss hm⟩
  refine ⟨ceiling hi,(a.y.G:ℚ),(a.y.B:ℚ),earned a.ts,hc,hx,hm',hl,time_mono _,
    ?_,fun _ => Nat.cast_nonneg _,?_,coverage h.edges⟩
  · simp [earned,floorCost]
  intro i hi'
  exact Force.more (Nat.cast_nonneg _) (hs _ (point_mem hi')) (point_time a.ts i) le_rfl

lemma ValidRank.volume (h : ValidRank a lo hi N) : a.parcel.vol = (a.volume:ℚ) := by
  have h₀ := h.fit
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  have hv := Box.cube h₀.1.2
  rw [Rise.shape h.grid.shape] at hv
  exact hv

end
end Koala7054.Columns.ShellProof
