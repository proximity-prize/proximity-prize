import ProximityPrize.SubmissionLower.BookShellRoute7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7000.TriNodeRank (triCount)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W Q V v r i j k : ℕ} {U : Submodule L Source2}
  {T G B : ℚ} {b c : Parcel} {I J : ℕ → ℚ} {f : Frame} {ss : List Frame}
  {cost : Frame → ℚ}

structure Tabs (b : Parcel) (V : ℕ) (ss : List Frame) (i j : ℕ) : Prop where
  sizes : within b ss = true
  outer : Variable.inspected b V Window.y beginAt (outerSlots ss) i = true
  core : Variable.inspected b.full V Window.y coreAt (coreSlots ss) j = true

def Settled (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A W : ℕ) (b : Parcel) (ss : List Frame) (limit : ℕ) : Prop :=
  (∃ I, Priced M F A W b I) ∧
  ∃ cost, Account M F A W b ss cost ∧ integrateFrames cost ss ≤ (limit:ℚ)/1000000^3

lemma tabs_settle (he : W < p7000) (h : Funded M F A b) (hv : b.vol = (V:ℚ))
    (ht : Tabs b V ss i j) {rest : Frame → ℚ} (hr : Follows M F A W b ss rest)
    (hb : integrateFrames rest (nextFrames ss) ≤ (k:ℚ)/1000000^3) :
    Settled M F A W b ss (i+j+k) := by
  obtain ⟨I,hI⟩ := pricing h he.le
  obtain ⟨J,hJ⟩ := pricing h.full he.le
  refine ⟨⟨I,hI⟩,_,account_of hI hJ ht.sizes hr,?_⟩
  have ho := Variable.checked_bill hI hv ht.outer
  have hc := Variable.checked_bill hJ hv ht.core
  rw [integrate_balance,Nat.cast_add,Nat.cast_add,add_div,add_div]
  exact add_le_add (add_le_add ho hc) hb

lemma tabs_end (he : W < p7000) (h : Funded M F A b) (hv : b.vol = (V:ℚ))
    (ht : Tabs b V ss i j) (hend : nextFrames ss = []) :
    Settled M F A W b ss (i+j) := by
  have hr : Follows M F A W b ss (fun _ => 0) := by
    constructor <;> simp [hend]
  simpa only [Nat.add_zero] using tabs_settle he h hv ht hr (k:=0) (by simp [hend,integrateFrames])

lemma tabs_next (he : W < p7000) (h : Funded M F A b) (hv : b.vol = (V:ℚ))
    (ht : Tabs b V ss i j) (hn : Encloses b c) (hc : Settled M F A W c (nextFrames ss) k) :
    Settled M F A W b ss (i+j+k) := by
  obtain ⟨hi,g,hg,hcost⟩ := hc
  refine tabs_settle he h hv ht (rest:=g) ⟨hg.funded,?_⟩ hcost
  intro f hf r hfr hr _
  exact ⟨c,hn,hi,hg.quote f hf r hfr hr⟩

def scheduleOK (w Q : ℕ) : ℕ → List Frame → Bool
  | r, [] => decide (p7000 ≤ r)
  | r, s::ss => decide (s.t = r) && s.valid w Q && scheduleOK w Q (s.t+s.d) ss

theorem Account.step (h : Account M F A W b ss cost) (hf : f ∈ ss)
    (hlim : Limit M F b.D b.w A W T G B U)
    (he : W ≤ Q) (hq : Q < p7000) (hd : f.valid b.w Q = true) (hr : f.t ≤ r) :
    1000*Layer.rank M U b.D b.w A W r ≤
      1000*Layer.rank M U b.D b.w A W (r+1) + ((A:ℚ)+1)*cost f := by
  by_cases hne : shelf M U b.D b.w A W r = ⊥
  · rw [rank_zero hne]
    have hy : 0 ≤ cost f := le_trans (by unfold Frame.money; positivity) (h.funded f hf)
    have hx : 0 ≤ Layer.rank M U b.D b.w A W (r+1) := by unfold Layer.rank; positivity
    rw [mul_zero]
    positivity
  have hrW : r < W := by
    by_contra! hg
    exact hne (pool_gone (by have : b7000 = 131071 := rfl; omega) hg)
  obtain ⟨_,x,hx,hx',hmiss⟩ := cut_step hlim hrW he hq hd hne
  rw [hx]
  rcases h.quote f hf r hr hrW with hfull|⟨c,hD,hw,hl,hz,hn,hc⟩
  · linarith only [hx',hfull]
  · linarith only [hmiss c hD hw hl hz hn,hc]

lemma accumulate {z : ℕ → ℚ} {a : ℚ} {w : ℕ} (hs : scheduleOK w Q r ss = true)
    (hend : ∀ i, p7000 ≤ i → z i = 0)
    (hh : ∀ f ∈ ss, f.valid w Q = true → ∀ i, f.t ≤ i → z i ≤ z (i+1) + a*cost f) :
    z r ≤ a * integrateFrames cost ss := by
  induction ss generalizing r with
  | nil =>
    have hr : p7000 ≤ r := of_decide_eq_true hs
    simp [integrateFrames,hend r hr]
  | cons s ss ih =>
    simp only [scheduleOK,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨rfl,hv⟩,hs⟩ := hs
    have hblock (n : ℕ) : z s.t ≤ z (s.t+n) + a*((n:ℚ)*cost s) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [←Nat.add_assoc s.t n 1,Nat.cast_succ]
        linarith only [hn,hh s (List.mem_cons_self ..) hv (s.t+n) (Nat.le_add_right ..)]
    have htail := ih hs (fun f hf => hh f (List.mem_cons_of_mem _ hf))
    rw [integrateFrames]
    linarith only [hblock s.d,htail]

theorem cascade (hb : Funded M F A b) (he : W ≤ Q) (hq : Q < p7000)
    (hw : scheduleOK b.w Q 0 ss = true) (hi : Settled M F A W b ss k)
    (hp : k ≤ 1000*24*triCount b.D b.w b.w (b.w/2)*v*1000000^3)
    (hs : Supply M F b.D b.w A W v) : False := by
  obtain ⟨_,cost,account,paid⟩ := hi
  obtain ⟨T,G,B,y,h⟩ := hb
  obtain ⟨U,hsize,hpay⟩ := hs
  have hu : Limit M F b.D b.w A W T G B U := ⟨h.tar,h.low,he.trans hq.le,hpay⟩
  have hend (r : ℕ) (hr : p7000 ≤ r) :
      1000*Layer.rank M U b.D b.w A W r = 0 := by
    rw [rank_zero (pool_gone (by have : b7000 = 131071 := rfl; omega) (he.trans (hq.le.trans hr))),
      mul_zero]
  have hsum := accumulate (cost:=cost) (a:=(A:ℚ)+1) hw hend
    (fun f hf hd _ hr => account.step hf hu he hq hd hr)
  have hcap : (k:ℚ)/1000000^3 ≤ 1000*24*(triCount b.D b.w b.w (b.w/2):ℚ)*v := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hp
  have hfin := (Nat.cast_lt (α:=ℚ)).mpr hsize
  push_cast at hfin
  have hlast := hsum.trans (mul_le_mul_of_nonneg_left (paid.trans hcap) (by positivity))
  unfold Layer.rank shelf at hlast
  linarith only [hfin,hlast]

end
end Koala7054.Layer.Persistent.Shell
