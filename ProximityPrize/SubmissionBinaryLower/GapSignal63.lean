import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.ScalarLift
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open B6407Table4Common B6407Table4Common.KerD45Data B6401Params B6401FactorBound
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" => BinaryIRSProfile.Index

/-- Upper bound on the number of missing agreements after removing the locations of order zero. -/
noncomputable def gapLoss63 (D:KerD45Data) :=
 min D.n0 ((312821 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem gapLoss63_le (D:KerD45Data) : gapLoss63 D ≤ D.n0 := min_le_left _ _

theorem gapLoss63_or (D:KerD45Data) :
  gapLoss63 D=0 ∨ 4*gapLoss63 D + (D.W_F + 1 - 5*wY) ≤ 312821 + 2*D.n3 := by
 unfold gapLoss63
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def FullSignal67 (D:KerD45Data) (F:Finset I):Prop:=
 1477540≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+gapLoss63 D ∧
 ∃A:Finset I,1477540≤A.card ∧ G_val D.W_F D.k A<74501 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem gapSignal63 (D:KerD45Data) (A F:Finset I)
  (many:1477540≤A.card)
  (gap:G_val D.W_F D.k A<74501)
  (covers:∀i∈A,D.k i≠0→i∈F):
  FullSignal67 D F:=by
 refine ⟨?_,A,many,gap,covers⟩
 classical
 let Z₀:=Finset.univ.filter fun i=>D.k i=0
 let A₀:=A.filter fun i=>D.k i=0
 let A₁:=A.filter fun i=>D.k i=1
 let A₂:=A.filter fun i=>D.k i=2
 let A₃:=A.filter fun i=>3≤D.k i
 have a0:A₀.card≤D.n0:=by
  unfold n0 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have a3:A₃.card≤D.n3:=by
  unfold n3 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have ss:A₁∪A₂∪A₃⊆F\Z₀:=by
  intro i hi
  simp only [A₁,A₂,A₃,Finset.mem_union,Finset.mem_filter] at hi
  have g:i∈A∧D.k i≠0:=by rcases hi with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact ⟨m,by omega⟩
  exact Finset.mem_sdiff.mpr ⟨covers i g.1 g.2,fun h=>g.2 (Finset.mem_filter.mp h).2⟩
 have dj:Disjoint A₁ A₂:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have x:=(Finset.mem_filter.mp a).2
  have y:=(Finset.mem_filter.mp b).2
  omega
 have dk:Disjoint (A₁∪A₂) A₃:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have y:=(Finset.mem_filter.mp b).2
  rcases Finset.mem_union.mp a with a|a <;>have x:=(Finset.mem_filter.mp a).2 <;>omega
 have le:=Finset.card_le_card ss
 rw[Finset.card_union_of_disjoint dk,Finset.card_union_of_disjoint dj] at le
 have whole:A⊆A₀∪(F\Z₀):=by
  intro i hi
  by_cases h:D.k i=0
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨covers i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card whole).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<74501 at gap
 change 1477540≤(F\Z₀).card + min D.n0 ((312821 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1≥5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
