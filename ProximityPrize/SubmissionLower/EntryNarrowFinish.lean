import ProximityPrize.SubmissionLower.EntryNarrowBoard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail
open Auto
variable {N z x i j : ℕ}

/-- Once the first factor is too costly in tags, its own fee suffices. -/
theorem solo (b u n N z : ℕ) (hc : Pay 0 b b u 0 0 1000000 n 0 (n*(b-1)) z) :
    Rejected b u n N := by
  intro E _ _ _ k _ _ _ _ ρ f D₀ S₀ F J H g fit τ hlo hhi stock count raw h he hu hb ht hs hmax hn hN
  subst b u
  have hready : ReadyFactor k f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
      H.totalDegree (Raw.index H) (hits f (fieldJet E ρ f) H) :=
    ⟨h.incidence,h.active,h.degree,h.weight,h.box,h.access g le_rfl hb ht⟩
  have hb₀ : 0 < H.totalDegree := by have := h.incidence.index_le; have := h.positive; omega
  refine hc.deny (Bundle.empty (g:=g)) hready le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
    (by simp) (by simp) ?_
  rw [Nat.zero_mul,Nat.add_zero,show n*H.totalDegree=n*(H.totalDegree-1)+n by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hb₀]
    rw [Nat.mul_add,Nat.mul_one],Nat.add_mul]
  rw [Nat.add_comm (n*(H.totalDegree-1)*1000000000000)]
  exact Nat.add_lt_add_right hn _

inductive Piece : Type where
  | mark {b u n N : ℕ} (proof : Rejected b u n N)

def splice (b u n : ℕ) : List Piece → Bool
  | [] => decide (narrowCap b u ≤ n*1000000000000)
  | @Piece.mark r t i j _ :: ps => decide (r=b ∧ t=u ∧ i≤n) && splice b u j ps

def columns (u : ℕ) (l : ℕ) : List (List Piece) → Bool
  | [] => decide (ticketLimit u < l)
  | ps :: qs => splice l u (2069*u) ps && columns u (l+1) qs

def first (u : ℕ) := max ((u+2)/3) (edgeBase u)

def ledger (i : ℕ) : List (List (List Piece)) → Bool
  | [] => decide (17 < i)
  | qs :: rs => columns i (first i) qs && ledger (i+1) rs

def Gone (b u x : ℕ) :=
  ∀ n N : ℕ, Rejected b u n N → n*1000000000000<x → x≤N*1000000000000 → False

private theorem splice.ok {ps : List Piece} (h : splice b u n ps=true)
    (hn : n*1000000000000 < x) (hx : x ≤ narrowCap b u) (hg : Gone b u x) : False := by
  induction ps generalizing n with
  | nil =>
    rw [splice,decide_eq_true_eq] at h
    omega
  | cons v ps ih =>
    cases v with
    | @mark r t i j hv =>
      rw [splice,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,hi⟩,ht⟩ := h
      rcases le_or_gt x (j*1000000000000) with hh|hh
      · exact hg i j hv ((Nat.mul_le_mul_right _ hi).trans_lt hn) hh
      exact ih ht hh

private theorem columns.ok {qs : List (List Piece)} (h : columns u l qs=true)
    (hl : l ≤ b) (h₀ : NarrowRange b u x) (hg : Gone b u x) : False := by
  induction qs generalizing l with
  | nil =>
    rw [columns,decide_eq_true_eq] at h
    exact h.not_ge (hl.trans h₀.high)
  | cons ps qs ih =>
    rw [columns,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|ht
    · subst l
      exact splice.ok h.1 h₀.first h₀.last hg
    exact ih h.2 ht

private theorem ledger.ok {rs : List (List (List Piece))} (h : ledger i rs=true)
    (hi : i ≤ u) (h₀ : NarrowRange b u x) (hg : Gone b u x) : False := by
  induction rs generalizing i with
  | nil =>
    rw [ledger,decide_eq_true_eq] at h
    exact h.not_ge (hi.trans h₀.upper)
  | cons qs rs ih =>
    rw [ledger,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with he|ht
    · subst i
      have := h₀.feasible
      exact columns.ok h.1 (max_le (by omega) h₀.low) h₀ hg
    exact ih h.2 ht

def Complete := ∀ b u x : ℕ, NarrowRange b u x → Gone b u x → False

theorem finish (rs : List (List (List Piece))) (h : ledger 3 rs=true) : Complete :=
  fun _ _ _ c d => ledger.ok h c.lower c d

end Trail

theorem Leading.small_resolved_of (a : Leading ρ f E J H 2069)
    (g : MidConcrete k f jets) (fit : Fits f 132125)
    (τ : JetTrace ρ f D₀ S₀) (hlo : 981 ≤ D₀.natDegree) (hhi : D₀.natDegree ≤ 1042)
    (stock : ∀ R H : Form k, MidPrimeCase f jets R H → False)
    (count : f.labels.card = 264940000000000000) (s : RawSeed ρ f F)
    (hb : H.totalDegree ≤ 150) (hu : Raw.index H ≤ 65)
    (branch : H ∣ F ∨ Eligible H.totalDegree (Raw.index H))
    (hmax : ∀ G L : Form k, Leading ρ f E G L 2069 → L.totalDegree ≤ 150 →
      Raw.index L ≤ 65 → Eligible L.totalDegree (Raw.index L) →
      (hits f jets L).card ≤ (hits f jets H).card)
    (hc : Trail.Complete) : False := by
  apply hc _ _ _ (a.narrow_range g fit τ hlo hhi stock hb hu)
  intro n N hr
  exact hr g fit τ hlo hhi stock count s a rfl rfl hb hu branch hmax

end Aster71.Contact.Entry
end
