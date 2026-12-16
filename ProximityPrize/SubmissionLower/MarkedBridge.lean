import ProximityPrize.SubmissionLower.Band78_RescueSpecsCore
import ProximityPrize.SubmissionLower.StrongH
import ProximityPrize.SubmissionLower.DD2406

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6980.Marked
open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore
open Koala6978.Band78.RescueSpecsCore
open Koala6978.Band78A1.PairBanks
open Koala6980.Filtration
open scoped Classical
noncomputable section

abbrev env : Shape := ⟨2978, 4145, 900, 491000⟩

def first (x : Source) (U a s : ℕ) : P1_7.Bank :=
  ⟨⟨500, x.b + (x.j+x.j/2)*(a-1), 0, U+(x.j+x.j/2)*s⟩,0,0⟩

def more (t : Option (Fin 7)) (a : ℕ) : List (P1_7.Bank × ℕ) :=
  match t with
  | none => []
  | some i => [(bankDD i a, resDD i)]

structure Ticket where
  U : ℕ
  a : ℕ
  l : ℕ
  s : ℕ
  t : Option (Fin 7)
  loss : ℕ
  pts : ℕ
  fee : ℕ
  e : ℕ
  v : ℕ

def Ticket.spec (r : Ticket) (x : Source) : NormalSpec :=
  ⟨(first x r.U r.a r.s,0) :: more r.t r.a, r.a, r.s, r.fee - extraNat r.a r.s,
    r.loss, r.pts, r.e, r.v, 1,2,1,1⟩

def Ticket.valid (r : Ticket) (x : Source) : Bool :=
  checkH x r.U r.a r.l && (r.spec x).ok 2407 2599 env &&
    decide (extraNat r.a r.s ≤ r.fee ∧ 2 ≤ r.a ∧ r.a ≤ 7 ∧ 1 ≤ r.s ∧ r.s ≤ 74)

def HasRows {u del} {M : Model u del} {D : PoleData M.overhead.toNat}
    (Crt : CRTLift D) (G : Jet) (t : Option (Fin 7)) : Prop :=
  ∀ st ∈ more t (jetDegree G),
    ∃ Q ∈ evaluated Crt (word M) st.1.shape
      (HelperSource.cutoffCount st.1.shape 179526 M.overhead.toNat st.2 - 1), ¬ G ∣ Q

theorem piece {u del} {M : Model u del} {Γ T : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2407 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2599)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (sub : T ⊆ Γ) (roots : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0)
    {x : Source} (good : Sound x) (r : Ticket) (ok : r.valid x = true)
    (ha : jetDegree G = r.a) (low : r.l ≤ seedDegree G) (high : seedDegree G ≤ r.s)
    (rows : HasRows (M := M) Crt G r.t) :
    Nonempty (NormalPiece F Crt env T r.fee r.e r.v) := by
  unfold Ticket.valid at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hok, spec⟩, pay, ha2, ha7, hs1, hs74⟩ := ok
  obtain ⟨S,H,hS,hex,hn,hb,hu,hm⟩ :=
    strongH good hok F sub Crt lo hi noPole residues ha2 ha7 hs1 hs74 prime slope ha low high roots
  have card : (T \ S).card ≤ extraNat r.a r.s := by
    exact_mod_cast hex.trans (extra_le _ _)
  refine normal_with_exception (fee := (r.spec x).fee) (S := S) ?_ card ?_
  · apply normal_piece_of_marked_spec (by decide : env.J ≤ env.B) le_rfl F Crt (r.spec x)
      spec lo hi noPole residues prime slope ha.le high (fun _ h => sub (hS h))
      (fun γ h => roots γ (hS h))
    intro st mem
    rcases List.mem_cons.mp mem with h|h
    · subst st
      exact Or.inr (constant_row F slope hn hb hu hm)
    · unfold HasRows at rows
      rw [ha] at rows
      exact Or.inl (rows st h)
  · change r.fee - extraNat r.a r.s + extraNat r.a r.s ≤ r.fee
    exact (Nat.sub_add_cancel pay).le

#print axioms piece
end
end Koala6980.Marked
