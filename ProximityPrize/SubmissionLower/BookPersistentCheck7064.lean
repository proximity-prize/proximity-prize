import ProximityPrize.SubmissionLower.BookPersistentGeometry7064
import ProximityPrize.SubmissionLower.BookRankBridge7059

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.RisePersistent
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Fast Range Rise
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000)
open Koala7014.Bezout4Cap
open K1 (K)
open K1_14 (L)
open Koala7054.Layer
open Koala7054.Layer.Persistent (Path norm)

structure Plan where
  edges : List (List ℕ)
  times : Persistent.Schedule

def Plan.units (u : Plan) (i j : ℕ) : ℕ :=
  ((u.edges[j]?.getD [])[i]?).getD 0

def point (s : List Stop) (i : ℕ) := (s[s.length - (i+1)]?).getD ⟨0,0,0⟩

def atTime (s : List Stop) : ℕ → ℕ
  | 0 => (point s 0).v
  | i+1 => max (atTime s i) (point s (i+1)).v

def floorCost (s : List Stop) : ℕ → ℕ
  | 0 => 0
  | i+1 => (point s i).z

def earned (s : List Stop) (i : ℕ) : ℚ := floorCost s i

lemma time_mono (s : List Stop) : Monotone (atTime s) :=
  monotone_nat_of_le_succ fun i => by rw [atTime]; exact le_max_left _ _

lemma point_time (s : List Stop) (i : ℕ) : (point s i).v ≤ atTime s i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [atTime]; exact le_max_right _ _

lemma point_mem {s : List Stop} {i : ℕ} (hi : i < s.length) : point s i ∈ s := by
  have hp : s.length - (i+1) < s.length := by omega
  rw [point,List.getElem?_eq_getElem hp]
  exact List.getElem_mem hp

def covers (u : Plan) (s : List Stop) (q : Ticket) :=
  (List.range (s.length+1)).all fun j =>
    (List.range j).all fun i =>
      let x := u.units i j
      decide (floorCost s i*1000000^3 + x^2*(q.G*x+q.B*1000000) ≤ floorCost s j*1000000^3)

lemma coverage {u : Plan} {s : List Stop} {q : Ticket} (h : covers u s q = true) :
    ∀ j ≤ s.length, ∀ i < j,
      earned s i + Koala7054.Layer.price (q.G:ℚ) (q.B:ℚ) (norm (u.units i j)) ≤ earned s j := by
  simp only [covers,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  intro j hj i hi
  have hh := h j (Nat.lt_succ_of_le hj) i hi
  let x : ℚ := u.units i j
  have hv : (floorCost s i:ℚ)*1000000^3 + x^2*((q.G:ℚ)*x+(q.B:ℚ)*1000000) ≤
      (floorCost s j:ℚ)*1000000^3 := by
    dsimp only [x]
    exact_mod_cast hh
  change (floorCost s i:ℚ) + Koala7054.Layer.price (q.G:ℚ) (q.B:ℚ) (x / 1000000) ≤ (floorCost s j : ℚ)
  unfold Koala7054.Layer.price
  linarith only [hv]

def paidBy (d : Seed) (q : Ticket) (u : Plan) (p : List Persistent.Pulse) :=
  decide ((finish d).volume * Persistent.bill q.pad p u.times ≤
    24*d.grid.C.count.toNat*d.lower*1000000^3)

/-- Enumerate just the contiguous partitions. At a recursive call j is the
    next right endpoint. Every earlier endpoint gives one child. -/
def check (d : Seed) (q : Ticket) (s : List Stop) (u : Plan) :
    ℕ → ℕ → List Persistent.Pulse → Bool
  | 0, _, p => paidBy d q u p.reverse
  | _+1, 0, p => paidBy d q u p.reverse
  | k+1, j+1, p => (List.range (j+1)).all fun i =>
      check d q s u k i ((atTime s i,u.units i (j+1))::p)

lemma check_sound {u : Plan} {s : List Stop} {d : Seed} {q : Ticket}
    {j : ℕ} {p : List Persistent.Pulse} (hp : Path (atTime s) u.units j p)
    {fuel : ℕ} {a : List Persistent.Pulse} (hk : j ≤ fuel)
    (h : check d q s u fuel j a = true) : paidBy d q u (p.reverse ++ a).reverse = true := by
  induction hp generalizing fuel a with
  | nil =>
    cases fuel <;> simpa only [check,List.reverse_nil,List.nil_append] using h
  | @step i j p hp hij ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [check,List.all_eq_true,List.mem_range] at h
        have hg := ih (fuel:=k) (by omega) (h i hij)
        simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using hg

def ok (u : Plan) (d : Seed) (q : Ticket) (s : List Stop) :=
  Persistent.fills 0 u.times && covers u s q &&
  check d q s u s.length s.length []

variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {d : Seed} {hi W : ℕ} {ts : List Stop} {y : Ticket} {u : Plan}

lemma verify (h : ok u d y ts = true) (hs : secured M₀ P d hi ts)
    (hg : Ready d.grid) (hd : (finish d).run = true)
    (ht : y.ready d hi = true) (hx : d.grid.D < p7000)
    (hw : W ≤ p7000) (hp : Supply M₀ P d.grid.D d.grid.w d.a W d.lower) : False := by
  obtain ⟨hc,hu⟩ := Ticket.sound hd hg.shape ht
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨hf,he⟩,hb⟩ := h
  obtain ⟨U,hsize,hpay⟩ := hp
  have hl : Limit M₀ P d.grid.D d.grid.w d.a W (ceiling hi) y.G y.B U :=
    ⟨hc,hx,hw,hpay⟩
  have hn : shelf M₀ U d.grid.D d.grid.w d.a W 0 ≠ ⊥ := by
    intro hz
    unfold shelf at hz
    rw [hz,finrank_bot] at hsize
    omega
  have hz : earned ts 0 = 0 := by simp [earned,floorCost]
  have hbp (i : ℕ) : 0 ≤ earned ts i := Nat.cast_nonneg _
  have hforce (i : ℕ) (hi' : i < ts.length) :
      Force M₀ P d.grid.D d.grid.w d.a (ceiling hi) (atTime ts i) (earned ts (i+1)) :=
    Force.more (Nat.cast_nonneg _) (hs _ (point_mem hi')) (point_time ts i) le_rfl
  obtain ⟨p,hp,hpaid⟩ := Persistent.close hl hn (time_mono ts) hz hbp hforce (coverage he) hu hf
  have hb' := check_sound hp le_rfl hb
  simp only [paidBy,List.reverse_reverse,List.append_nil,decide_eq_true_eq] at hb'
  have hv : Roof.power (Slim.box d.grid.D d.grid.w) *
      ((Persistent.bill y.pad p u.times : ℚ) / 1000000^3) ≤
      24 * (triCount d.grid.D d.grid.w d.grid.w (d.grid.w/2) : ℚ) * d.lower := by
    have hvol := Box.cube hd
    rw [Rise.shape hg.shape] at hvol
    rw [hvol,←mul_div_assoc,div_le_iff₀ (by norm_num)]
    rw [←hg.board,←card_eq hg.shape,table_count,Int.toNat_natCast] at hb'
    exact_mod_cast hb'
  have hm := (Nat.cast_lt (α:=ℚ)).mpr hsize
  push_cast at hm
  unfold Layer.rank shelf at hpaid
  linarith only [hm,hpaid,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (d.a:ℚ)+1)]

theorem finalize (d : Seed) (lo hi N : ℕ) (ts : List Stop) (y : Ticket) (u : Plan)
    (hg : Ready d.grid) (h : doors d lo hi ts)
    (ht : y.ready d hi = true) (hq : ok u d y ts = true)
    (h₀ : fitAll d lo hi N ts = true) : Works lo hi N := by
  simp only [fitAll,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := h.sound (P:=P) rule hm hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (funded (Safe.ok _ _ _ _ ha) he hg hm)

end
end Koala7054.Columns.RisePersistent
