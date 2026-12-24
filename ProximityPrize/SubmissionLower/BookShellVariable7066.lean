import ProximityPrize.SubmissionLower.BookShellCheck7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Variable
def ledger (k : Window → ℕ) (z : Window → ℤ) (f : ℕ → ℚ) : List Window → ℚ
  | [] => 0
  | r::s => (r.d:ℚ)*due (k r) (z r) (f r.t) + ledger k z f s

def selected (k : Window → ℕ) (z : Window → ℤ) (f : ℕ → ℚ) : List Window → Schedule
  | [] => []
  | r::s => (r.t,r.d * scaleAt (k r) (z r) (f r.t)) :: selected k z f s

lemma ledger_support (k : Window → ℕ) (z : Window → ℤ) (V m l : ℚ) (I J : ℕ → ℚ)
    (s : List Window) :
    let f := load V m l I
    let g := load V m l J
    let u := selected k z f s
    ledger k z f s + V * total m l J u ≤ ledger k z g s + V * total m l I u := by
  let f := load V m l I
  let g := load V m l J
  change ledger k z f s + V * total m l J (selected k z f s) ≤
    ledger k z g s + V * total m l I (selected k z f s)
  induction s with
  | nil => simp [ledger,selected,total]
  | cons r s ih =>
    have ht := mul_le_mul_of_nonneg_left (supports (k r) (z r) (f r.t) (g r.t))
      (Nat.cast_nonneg (α:=ℚ) r.d)
    rw [ledger,ledger,selected,total,total,Nat.cast_mul]
    unfold f g load at ht ih ⊢
    linarith only [ht,ih]

def invoice (m l V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (p : List Pulse) (r : Window) : ℤ :=
  let a : ℤ := (V:ℤ) * (((m-posted r.t p:ℕ):ℤ)^3 - ((l-posted r.t p:ℕ):ℤ)^3)
  max (1000*a) ((k r:ℤ)*a + z r)

def chargeList (m l V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (p : List Pulse) : List Window → ℤ
  | [] => 0
  | r::s => (r.d:ℤ) * invoice m l V k z p r + chargeList m l V k z p s

lemma receipt (m l V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (p : List Pulse) (r : Window) :
    due (k r) (z r) (load V (norm m) (norm l) (fun t => norm (posted t p)) r.t) =
      (invoice m l V k z p r : ℚ) / 1000000^3 := by
  simp only [due,load,shell,norm_gap,invoice]
  push_cast
  have hm (x y : ℚ) : max x y / 1000000^3 = max (x/1000000^3) (y/1000000^3) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
  rw [hm]
  congr 1 <;> unfold norm <;> ring

lemma ledger_eq (m l V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (p : List Pulse) (s : List Window) :
    ledger k z (load V (norm m) (norm l) (fun t => norm (posted t p))) s =
      (chargeList m l V k z p s : ℚ) / 1000000^3 := by
  induction s with
  | nil => simp [ledger,chargeList]
  | cons r s ih =>
    rw [ledger,receipt,ih,chargeList]
    push_cast
    ring

theorem bill_ledger {v : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {m l n : ℕ} {I : ℕ → ℚ}
    (h : ∀ u, ∃ p, Path v e n p ∧
       total (norm m) (norm l) I u ≤ ((bill m p u : ℚ) - bill l p u) / 1000000^3)
    (V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (s : List Window) :
    ∃ p, Path v e n p ∧
      ledger k z (load V (norm m) (norm l) I) s ≤
        (chargeList m l V k z p s : ℚ) / 1000000^3 := by
  let u := selected k z (load V (norm m) (norm l) I) s
  obtain ⟨p,hp,hc⟩ := h u
  refine ⟨p,hp,?_⟩
  rw [sub_div,←bill_eq,←bill_eq,←total_eq] at hc
  have he := ledger_support k z V (norm m) (norm l) I (fun t => norm (posted t p)) s
  dsimp only at he
  rw [←ledger_eq]
  unfold u at hc
  linarith only [he,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) V)]


open K1 (K)
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W V fuel j : ℕ} {k : Window → ℕ}
  {b : Parcel} {I : ℕ → ℚ} {s : List Window} {z : Window → ℤ} {limit : ℕ}

def inspect (b : Parcel) (V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (s : List Window) (limit : ℕ) :
    ℕ → ℕ → List Pulse → Bool
  | 0, _, p => decide (chargeList b.m b.l V k z p.reverse s ≤ (limit:ℤ))
  | _+1, 0, p => decide (chargeList b.m b.l V k z p.reverse s ≤ (limit:ℤ))
  | q+1, j+1, p => (List.range (j+1)).all fun i =>
      inspect b V k z s limit q i ((b.v i,b.e i (j+1))::p)

def inspected (b : Parcel) (V : ℕ) (k : Window → ℕ) (z : Window → ℤ) (s : List Window) (limit : ℕ) :=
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


end Variable
end
end Koala7054.Layer.Persistent.Shell
