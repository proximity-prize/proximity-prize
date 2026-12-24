import ProximityPrize.SubmissionLower.BookShellAdaptive7066
import ProximityPrize.SubmissionLower.RankShell7066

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

/-- The nesting certificate depends only on the cut and the dimensions.
    Rank doors and ordinary doors use the same parcel and exact inequalities. -/
lemma ValidRank.encloses66 (h : ValidRank a lo hi N) (hn : nested a b = true) :
    Encloses a.parcel b.parcel := by
  simp only [nested,Bool.and_eq_true,decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hl,hw⟩,hd⟩,hu⟩ := hn
  refine ⟨hl,hw,?_,?_⟩
  · have he := (Nat.cast_le (α:=ℚ)).mpr hd
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hl,Nat.cast_mul,Nat.cast_sub h.cut] at he
    push_cast at he
    simp only [Sheet.parcel,Koala7054.Layer.Persistent.norm]
    linarith only [he]
  · have he := (Nat.cast_le (α:=ℚ)).mpr hu
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hw,Nat.cast_mul,Nat.cast_sub h.cut] at he
    push_cast at he
    simp only [Sheet.parcel,Koala7054.Layer.Persistent.norm]
    linarith only [he]

/-- Pages with rank doors produce the same numerical certificate.
    The interior continuation can itself come from either kind of page. -/
theorem last_rank_page (ha : ValidRank a lo hi N) (ht : Tabs a.parcel a.volume ss i j)
    (h : nextFrames ss = []) : Certified lo hi N a ss (i+j) := by
  intro _ _ _ _ P rule hm hn _ he
  exact tabs_end he (ha.result (P:=P) rule hm hn).1 ha.volume ht h

theorem next_rank_page (ha : ValidRank a lo hi N) (ht : Tabs a.parcel a.volume ss i j)
    (hc : Certified lo hi N b (nextFrames ss) k) (hb : b.d.a = a.d.a)
    (hnest : nested a b = true) : Certified lo hi N a ss (i+j+k) := by
  intro _ _ _ _ P rule hm hn W he
  have h := hc P rule hm hn W he
  rw [hb] at h
  exact tabs_next he (ha.result (P:=P) rule hm hn).1 ha.volume ht (ValidRank.encloses66 ha hnest) h

theorem adaptive_rank (ha : ValidRank a lo hi N) (hs : Certified lo hi N a ss k)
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
