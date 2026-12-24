import ProximityPrize.SubmissionLower.BookShellSum7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7000.TriNodeRank (triCount)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W r R V k fuel j : ℕ} {U : Submodule L Source2}
  {b c f : Parcel} {I J H : ℕ → ℚ} {s : List Window} {z : Window → ℤ} {limit : ℕ}

/-- Test the shell bill on every contiguous partition. There is no product
    of path spaces, since the three transfer-adjusted ledgers are separate. -/
def inspect (b : Parcel) (V k : ℕ) (z : Window → ℤ) (s : List Window) (limit : ℕ) :
    ℕ → ℕ → List Pulse → Bool
  | 0, _, p => decide (chargeList b.m b.l V k z p.reverse s ≤ (limit:ℤ))
  | _+1, 0, p => decide (chargeList b.m b.l V k z p.reverse s ≤ (limit:ℤ))
  | q+1, j+1, p => (List.range (j+1)).all fun i =>
      inspect b V k z s limit q i ((b.v i,b.e i (j+1))::p)

def inspected (b : Parcel) (V k : ℕ) (z : Window → ℤ) (s : List Window) (limit : ℕ) :=
  inspect b V k z s limit b.n b.n []

lemma inspect_sound {p a : List Pulse} (hp : Path b.v b.e j p)
    (hk : j ≤ fuel) (h : inspect b V k z s limit fuel j a = true) :
    chargeList b.m b.l V k z (p.reverse ++ a).reverse s ≤ (limit:ℤ) := by
  induction hp generalizing fuel a with
  | nil =>
    cases fuel <;> simpa only [inspect,List.reverse_nil,List.nil_append,decide_eq_true_eq] using h
  | @step i j p hp hij ih =>
    cases fuel with
    | zero => omega
    | succ q =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [inspect,List.all_eq_true,List.mem_range] at h
        have hg := ih (fuel:=q) (by omega) (h i hij)
        simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hg

lemma checked_bill (h : Priced M F A W b I) (hv : b.vol = (V:ℚ))
    (ht : inspected b V k z s limit = true) :
    ledger k z (b.cost I) s ≤ (limit:ℚ) / 1000000^3 := by
  obtain ⟨p,hp,hle⟩ := bill_ledger h.quote V k z s
  have h₀ := inspect_sound hp le_rfl ht
  rw [List.append_nil,List.reverse_reverse] at h₀
  have he : b.cost I = load V (norm b.m) (norm b.l) I := by
    ext t
    rw [Parcel.cost,load,hv]
  rw [he]
  exact hle.trans (div_le_div_of_nonneg_right (by exact_mod_cast h₀) (by norm_num))

structure Receipt (b : Parcel) (k : ℕ) (z : Window → ℤ) (s : List Window) (limit : ℕ) : Prop where
  paid : ∃ V : ℕ, b.vol = (V:ℚ) ∧ inspected b V k z s limit = true

lemma Receipt.bill (h : Receipt b k z s limit) (hc : Priced M F A W b I) :
    ledger k z (b.cost I) s ≤ (limit:ℚ) / 1000000^3 := by
  obtain ⟨V,hv,ht⟩ := h.paid
  exact checked_bill hc hv ht

theorem exact_bound {v L₁ L₂ L₃ : ℕ}
    (hb : Funded M F A b) (hc : Funded M F A c) (hf : Funded M F A f)
    (hbc : Encloses b c) (hcf : Encloses c f) (hl : f.l = 0)
    (he : W < p7000) (hd : 1000*W ≤ R*(p7000-W))
    (hw : coversTime 0 s = true)
    (hi : Receipt b (1000+R) beginAt s L₁) (hj : Receipt c (1000+R) middleAt s L₂)
    (hk : Receipt f 0 coreAt s L₃)
    (hp : L₁+L₂+L₃ ≤ 1000*24*triCount b.D b.w b.w (b.w/2)*v*1000000^3)
    (hs : Supply M F b.D b.w A W v) : False := by
  obtain ⟨I,hI⟩ := pricing hb he.le
  obtain ⟨J,hJ⟩ := pricing hc he.le
  obtain ⟨H,hH⟩ := pricing hf he.le
  obtain ⟨T,G,B,y,h⟩ := hb
  obtain ⟨U,hsize,hpay⟩ := hs
  have hu : Limit M F b.D b.w A W T G B U := ⟨h.tar,h.low,he.le,hpay⟩
  have hend (r : ℕ) (hr : p7000 ≤ r) :
      1000*Layer.rank M U b.D b.w A W r = 0 := by
    rw [rank_zero (pool_gone (by have : b7000 = 131071 := rfl; omega) (he.le.trans hr)),mul_zero]
  have hsum := sum_windows (u:=fun r => 1000*Layer.rank M U b.D b.w A W r) hend
    (step_bill hu he hd hI hJ hH hbc hcf hl) hw
  have hcap : (L₁:ℚ)+L₂+L₃ ≤
      1000*24*(triCount b.D b.w b.w (b.w/2):ℚ)*v*1000000^3 := by exact_mod_cast hp
  have hfin := (Nat.cast_lt (α:=ℚ)).mpr hsize
  push_cast at hfin
  have hs₀ := add_le_add (add_le_add (hi.bill hI) (hj.bill hJ)) (hk.bill hH)
  have hs₁ : (L₁:ℚ)/1000000^3+L₂/1000000^3+L₃/1000000^3 ≤
      1000*24*(triCount b.D b.w b.w (b.w/2):ℚ)*v := by
    rw [←add_div,←add_div,div_le_iff₀ (by norm_num)]
    exact hcap
  have hlast := hsum.trans (mul_le_mul_of_nonneg_left (hs₀.trans hs₁) (by positivity))
  unfold Layer.rank shelf at hlast
  linarith only [hfin,hlast]

end
end Koala7054.Layer.Persistent.Shell
