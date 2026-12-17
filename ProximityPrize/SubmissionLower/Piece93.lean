/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.DebitFinish93

/- Combining actual histories and exceptional pieces at 179506. The
   second-axis length is only used on one source, and seed mass is
   always charged to the source ideals. Codex GPT-6 adapting the
   MiddleGross6990 proof from the private q280 team, with gunjoh001
   8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
namespace Koala6993.Middle93
noncomputable section
open Finset Polynomial
open K1 (I K)
open K1_14 (Jet Equation jetAt L)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass mass_mono sectionDegree sum_union_le)
open K1_14_3 (Surface Parent)
open K1_14_4 (seedDegree)
open Research6966 Research6969
open Research6966.TerminalBanks (Pass)
open Research6969.JointProjection (Product exists_product measures)
open scoped Classical

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del} {Γ:Finset K}
  {F:P1.FamilyAt 179506 M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {word:I→L}

def AxisWitness (q : Surface) : Prop :=
  ∃ H : Equation, H ≠ 0 ∧ Polynomial.C H ∈ q.asIdeal ∧ KoalaRect.axisDegree H 1 ≤ 4193

structure Piece (F : P1.FamilyAt 179506 M Γ) (Crt : CRTLift D) (word : I → L) (T : Finset K) (fee eCap vCap : ℕ) where
  paid : Finset K
  parents : Finset Surface
  src : Finset (Ideal Ambient)
  payment : paid.card ≤ fee
  active : ∀ J ∈ src, Active J
  mass0 : mass src 0 ≤ eCap
  mass1 : mass src 1 ≤ vCap
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, Pass Crt word 179506 Research6966.AxisNarrow93.envelope q
  origin : ∀ q ∈ parents, ∃ J ∈ src, q.asIdeal = J.comap toJet
  axes : ∀ q ∈ parents, AxisWitness q
  cover : ∀ z ∈ T, z ∈ paid ∨ ∃ q ∈ parents, Research6969.Off93.OnSurface F q z

def Piece.of_card {T : Finset K} {fee : ℕ} (payment : T.card ≤ fee) :
    Piece F Crt word T fee 0 0 where
  paid := T
  parents := ∅
  src := ∅
  payment := payment
  active := by simp
  mass0 := by simp [mass]
  mass1 := by simp [mass]
  geo := by simp
  terminal := by simp
  origin := by simp
  axes := by simp
  cover := fun _ mem => Or.inl mem

def Piece.union {T U : Finset K} {a b e f v w : ℕ}
    (P : Piece F Crt word T a e v) (Q : Piece F Crt word U b f w) :
    Piece F Crt word (T ∪ U) (a+b) (e+f) (v+w) where
  paid := P.paid ∪ Q.paid
  parents := P.parents ∪ Q.parents
  src := P.src ∪ Q.src
  payment := (card_union_le _ _).trans (Nat.add_le_add P.payment Q.payment)
  active := fun J mem => (mem_union.mp mem).elim (P.active J) (Q.active J)
  mass0 := (sum_union_le (fun J => sectionDegree J 0) P.src Q.src).trans
    (Nat.add_le_add P.mass0 Q.mass0)
  mass1 := (sum_union_le (fun J => sectionDegree J 1) P.src Q.src).trans
    (Nat.add_le_add P.mass1 Q.mass1)
  geo := fun q mem => (mem_union.mp mem).elim (P.geo q) (Q.geo q)
  terminal := fun q mem => (mem_union.mp mem).elim (P.terminal q) (Q.terminal q)
  origin := fun q mem => (mem_union.mp mem).elim
    (fun h => let ⟨J,hJ,e⟩ := P.origin q h; ⟨J,mem_union_left _ hJ,e⟩)
    (fun h => let ⟨J,hJ,e⟩ := Q.origin q h; ⟨J,mem_union_right _ hJ,e⟩)
  axes := fun q mem => (mem_union.mp mem).elim (P.axes q) (Q.axes q)
  cover := fun z mem => (mem_union.mp mem).elim
    (fun h => (P.cover z h).imp (mem_union_left _) (fun ⟨q,hq,on⟩ => ⟨q,mem_union_left _ hq,on⟩))
    (fun h => (Q.cover z h).imp (mem_union_right _) (fun ⟨q,hq,on⟩ => ⟨q,mem_union_right _ hq,on⟩))

def Piece.restrict {T U : Finset K} {a e v : ℕ} (P : Piece F Crt word T a e v)
    (sub : U ⊆ T) : Piece F Crt word U a e v where
  paid := P.paid
  parents := P.parents
  src := P.src
  payment := P.payment
  active := P.active
  mass0 := P.mass0
  mass1 := P.mass1
  geo := P.geo
  terminal := P.terminal
  origin := P.origin
  axes := P.axes
  cover := fun z mem => P.cover z (sub mem)

theorem axis_of_project {S : Finset Surface} {H : Equation} (project : Product S H)
    (bound : KoalaRect.axisDegree H 1 ≤ 4193) : ∀ q ∈ S, AxisWitness q := by
  rcases project with yes | ⟨rfl,rfl⟩
  · exact fun q mem => ⟨H,yes.primitive.ne_zero,yes.vanishes q mem,bound⟩
  · simp

/-- Construct directional witnesses from a rescue's projected seed limit. -/
theorem axes_of_seed {S : Finset Surface} {src : Finset (Ideal Ambient)}
    (geo : ∀ q ∈ S, Parent q)
    (active : ∀ J ∈ src, Active J)
    (origin : ∀ q ∈ S, ∃ J ∈ src, q.asIdeal = J.comap toJet)
    (bound : mass src 1 ≤ 4193) : ∀ q ∈ S, AxisWitness q := by
  obtain ⟨H,h⟩ := exists_product S geo
  exact axis_of_project h ((Koala6978.ShaveS2Core.axisDegree_le_seedDegree H 1).trans
    ((measures h src active origin).2.trans bound))


theorem Piece.pay {a e v:ℕ} (P:Piece F Crt word Γ a e v)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    (cheap:a≤152700000000000000) (seed:v≤60000) :
    Γ.card≤274740684965377448 := by
  have cover : Γ.card ≤ (Γ \ P.paid).card + 152700000000000000 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add le_rfl (P.payment.trans cheap))
  have marks : ∀ z∈Γ \ P.paid,∃ q∈P.parents,Research6969.Off93.OnSurface F q z :=
    fun z hz => (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
  obtain ⟨f,h⟩:=exists_product P.parents P.geo
  have sc:=((measures h P.src P.active P.origin).2.trans P.mass1).trans seed
  rcases h with project|⟨empty,_⟩
  · exact finish93 (F:=F) Crt word lo hi P.geo P.terminal (w:=4193) le_rfl P.axes
      project sc sdiff_subset cover marks
  · have none : Γ \ P.paid = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨q,hq,_⟩:=marks z hz
      simp [empty] at hq
    rw [none,card_empty] at cover
    exact cover.trans (by decide)

theorem pay_union {T U:Finset K} {a b e f v w:ℕ}
    (P:Piece F Crt word T a e v) (Q:Piece F Crt word U b f w)
    (sub:Γ⊆T∪U) (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    (cheap:a+b≤152700000000000000) (seed:v+w≤60000) :
    Γ.card≤274740684965377448 :=
  ((P.union Q).restrict sub).pay lo hi cheap seed

#print axioms pay_union
end
end Koala6993.Middle93
