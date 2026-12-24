import ProximityPrize.SubmissionLower.BookShellCheck7065
import ProximityPrize.SubmissionLower.BookPersistentSemantic7064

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

structure Sheet where
  d : Seed
  loss : ℤ
  ss : ℕ
  tt : ℕ
  ts : List Stop
  y : Ticket
  u : Plan
  cut : ℕ

def Sheet.parcel (a : Sheet) : Parcel :=
  ⟨a.d.grid.D,a.d.grid.w,a.y.pad,a.cut,a.ts.length,atTime a.ts,a.u.units⟩

def Sheet.volume (a : Sheet) := (finish a.d).volume

structure Valid (a : Sheet) (lo hi N : ℕ) : Prop where
  grid : Ready a.d.grid
  loss : GoodLoss a.d.grid a.loss
  price : FracPrice lo a.ss a.tt
  doors : doorsSemantic a.d lo hi a.ss a.tt a.ts
  fees : a.y.ready a.d hi = true
  fit : fitAllPlus a.d a.loss lo hi N a.ts = true
  edges : covers a.u a.ts a.y = true
  cut : a.cut ≤ a.y.pad

variable {u₀ δ} {M : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M Γ}
  {lo hi N k : ℕ} {a b c : Sheet}

lemma Valid.result (h : Valid a lo hi N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M lo hi) (hn : N < Γ.card) :
    Funded M P a.d.a a.parcel ∧
    Supply M P a.parcel.D a.parcel.w a.d.a
      (a.d.grid.S*178798+M.overhead.toNat*(a.d.grid.D+a.d.grid.w)) a.d.lower := by
  have h₀ := h.fit
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  have hs := doorsSemantic_sound h.doors (P:=P) rule hm h.price h.grid.shape hd hu hn
  obtain ⟨hc,hm'⟩ := Ticket.sound hd h.grid.shape h.fees
  have hl : norm a.cut ≤ norm a.y.pad :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h.cut) (by norm_num)
  refine ⟨?_,fundedPlus (safePlus_ok _ _ _ _ _ ha) he h.grid h.loss hm⟩
  refine ⟨ceiling hi,(a.y.G:ℚ),(a.y.B:ℚ),earned a.ts,hc,hx,hm',hl,time_mono _,
    ?_,fun _ => Nat.cast_nonneg _,?_,coverage h.edges⟩
  · simp [earned,floorCost]
  intro i hi'
  exact Force.more (Nat.cast_nonneg _) (hs _ (point_mem hi')) (point_time a.ts i) le_rfl

lemma Valid.volume (h : Valid a lo hi N) : a.parcel.vol = (a.volume:ℚ) := by
  have h₀ := h.fit
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  have hv := Box.cube h₀.1.2
  rw [Rise.shape h.grid.shape] at hv
  exact hv

def nested (a b : Sheet) : Bool :=
  decide (b.d.grid.D ≤ a.d.grid.D) && decide (b.d.grid.w ≤ a.d.grid.w) &&
  decide (1000000*(a.d.grid.D-b.d.grid.D+2) ≤ (a.y.pad-a.cut)*a.d.grid.D) &&
  decide (1000000*(a.d.grid.w-b.d.grid.w+2) ≤ (a.y.pad-a.cut)*a.d.grid.w)

lemma nested_sound (h : Valid a lo hi N) (hn : nested a b = true) :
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

def setup (a b c : Sheet) (hi R : ℕ) (ss : List Window) (L₁ L₂ L₃ : ℕ) :=
  let W := a.d.grid.S*178798+hi*(a.d.grid.D+a.d.grid.w)
  decide (b.d.a = a.d.a) && decide (c.d.a = a.d.a) && nested a b && nested b c &&
    decide (c.cut = 0) && decide (W < p7000) && decide (1000*W ≤ R*(p7000-W)) &&
    coversTime 0 ss &&
    decide (L₁+L₂+L₃ ≤ 1000*24*a.d.grid.C.count.toNat*a.d.lower*1000000^3)

theorem settle (a b c : Sheet) (lo hi N R : ℕ) (ss : List Window) (L₁ L₂ L₃ : ℕ)
    (ha : Valid a lo hi N) (hb : Valid b lo hi N) (hc : Valid c lo hi N)
    (h : setup a b c hi R ss L₁ L₂ L₃ = true)
    (h₁ : inspected a.parcel a.volume (1000+R) beginAt ss L₁ = true)
    (h₂ : inspected b.parcel b.volume (1000+R) middleAt ss L₂ = true)
    (h₃ : inspected c.parcel c.volume 0 coreAt ss L₃ = true) : Works lo hi N := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hba,hca⟩,hab⟩,hbc⟩,he⟩,hw⟩,hr⟩,hs⟩,hf⟩ := h
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  obtain ⟨fa,hpay⟩ := ha.result (P:=P) rule hm hn
  have fb := (hb.result (P:=P) rule hm hn).1
  have fc := (hc.result (P:=P) rule hm hn).1
  rw [hba] at fb
  rw [hca] at fc
  have hW := Nat.add_le_add_left
    (Nat.mul_le_mul_right (a.d.grid.D+a.d.grid.w) hm.top) (a.d.grid.S*178798)
  have hmR := (Nat.mul_le_mul_left 1000 hW).trans
    (hr.trans (Nat.mul_le_mul_left R (Nat.sub_le_sub_left hW _)))
  rw [←ha.grid.board,←card_eq ha.grid.shape,table_count,Int.toNat_natCast] at hf
  exact exact_bound (L₁:=L₁) (L₂:=L₂) (L₃:=L₃) fa fb fc (nested_sound ha hab)
    (nested_sound hb hbc) he (hW.trans_lt hw) hmR hs
    ⟨a.volume,ha.volume,h₁⟩ ⟨b.volume,hb.volume,h₂⟩ ⟨c.volume,hc.volume,h₃⟩ hf hpay

end
end Koala7054.Columns.ShellProof
