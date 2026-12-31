import ProximityPrize.SubmissionLower.P16CliffAward

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


variable {ι : Type} [Fintype ι] {μ : ι → ℕ} {S : Split ι}

def atlas : ℕ → ℕ → List Part
  | 0,_ => [[]]
  | k+1,b =>
    (List.range (b/(k+1)+1)).flatMap fun i =>
      (atlas k (b-(k+1)*i)).map fun xs => if i=0 then xs else (k+1,i)::xs

theorem atlas_step (x : Part) (he : x∈atlas k b) : x∈atlas (k+1) b := by
  rw [atlas]
  refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),?_⟩
  exact List.mem_map.mpr ⟨x,by simpa using he,rfl⟩

theorem atlas_nil (k b : ℕ) : []∈atlas k b := by
  induction k with
  | zero => simp [atlas]
  | succ k ih => exact atlas_step _ ih

theorem atlas_mem (r : ℕ → ℕ) (xs : List ℕ)
    (hx : xs.Pairwise (· > ·))
    (hk : ∀ i∈xs,0 < i ∧ i≤k ∧ 0 < r i)
    (hb : pile xs (fun i => i*r i) ≤ b) :
    xs.map (fun i => (i,r i)) ∈ atlas k b := by
  induction k generalizing b xs with
  | zero =>
    cases xs with
    | nil => exact atlas_nil ..
    | cons i l => have := hk _ List.mem_cons_self;omega
  | succ k ih =>
    cases xs with
    | nil => exact atlas_nil ..
    | cons i l =>
      obtain ⟨hi,hi',he⟩ := hk _ List.mem_cons_self
      obtain ⟨hl,hh⟩ := List.pairwise_cons.mp hx
      have hh' (j) (hj : j∈l) : 0 < j ∧ j≤k ∧ 0 < r j := by
        have := hl _ hj
        have := hk _ (List.mem_cons_of_mem _ hj)
        omega
      rcases Nat.eq_or_lt_of_le hi' with rfl|ht
      · rw [atlas]
        rw [pile_cons] at hb
        have hr : r (k+1) ≤ b/(k+1) := by
          rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
          omega
        refine List.mem_flatMap.mpr ⟨r (k+1),List.mem_range.mpr (by omega),?_⟩
        refine List.mem_map.mpr ⟨_,ih l hh hh' (b:=b-(k+1)*r (k+1)) (by omega),?_⟩
        simp [he.ne']
      · apply atlas_step
        exact ih (i::l) hx (fun j hj => by
          rcases List.mem_cons.mp hj with rfl|hj
          · omega
          exact hh' j hj) hb

theorem catalogued (h : S.Valid b u w d L μ) : scheme S ∈ atlas (b-w) (b-w) := by
  have hc : S.mass ≤ b-w := by have := h.total;omega
  rw [Split.mass] at hc
  have ht := List.sum_toFinset (fun j => j*S.rank j) (S.S.sort_nodup (· ≥ ·))
  have hs : (S.S.sort (· ≥ ·)).toFinset=S.S := by ext;simp
  rw [hs] at ht
  apply atlas_mem _ _ (List.sortedGT_iff_pairwise.mp S.S.sortedGT_sort) _ (ht.ge.trans hc)
  intro j hj
  rw [mem_sort] at hj
  obtain ⟨hp,hr⟩ := h.rank_pos _ hj
  have h₀ := single_le_sum (f:=fun i => i*S.rank i) (fun _ _ => Nat.zero_le _) hj
  exact ⟨hp,(Nat.le_mul_of_pos_right j hr).trans (h₀.trans hc),hr⟩

variable {P : Pay}

def inspect (P : Pay) (b u w v : ℕ) : List Ledger → List Part → Bool
  | [], [] => true
  | y::ys,p::ps =>
    (y.terms.map key == p) && y.ready P b u w v && inspect P b u w v ys ps
  | _,_ => false

theorem found {p : Part} {ps : List Part} {ys : List Ledger}
    (h : inspect P b u w v ys ps=true) (hp : p∈ps) :
    ∃ y : Ledger,y.terms.map key=p ∧ y.ready P b u w v=true := by
  induction ys generalizing ps with
  | nil => cases ps <;> simp_all [inspect]
  | cons y ys ih =>
    cases ps with
    | nil => simp [inspect] at h
    | cons q qs =>
      simp only [inspect,Bool.and_eq_true,beq_iff_eq] at h
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨y,h.1⟩
      exact ih h.2 hp

def Bonded (P : Pay) (b u w v : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {S : Split ι} {μ : ι → ℕ} {d L : ℕ},
    S.Valid b u w d L μ → (∀ i,μ i ≤ 2*S.vertical i+S.full i+v) → Fintype.card ι=262144 → d≤132140 → award P b L d μ

theorem bonded {ys : List Ledger}
    (h : inspect P b u w v ys (atlas (b-w) (b-w))=true) : Bonded P b u w v := by
  intro ι _ S μ d L hv h₂ hn hd
  obtain ⟨y,hy,hc⟩ := found h (catalogued hv)
  exact award_of hv h₂ hn hd hy hc


def Backed (P : Pay) (b u w : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {S : Split ι} {μ : ι → ℕ} {d L : ℕ},
    S.Valid b u w d L μ → Fintype.card ι=262144 → d≤132140 → award P b L d μ

theorem backed {ys : List Ledger}
    (h : inspect P b u w (adjTwo w) ys (atlas (b-w) (b-w))=true) : Backed P b u w := by
  intro ι _ S μ d L hv hn hd
  exact bonded h hv hv.second hn hd

end Pine71.Spire.Third.Cliff
