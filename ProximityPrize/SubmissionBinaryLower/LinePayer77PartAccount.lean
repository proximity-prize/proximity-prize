import ProximityPrize.SubmissionBinaryLower.LinePayer77PartGate
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartSplit
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {Z₀ : Finset I} {M : Finset L} {d : Option L → uc7}
open Line77 ug2
variable {c : Plan} (h : c.Valid) (graph : udI D U P S r t u g ix loss)
 (ground:Ground M U D P S r t u g) (cap : ∀ i,D.k i ≤ 3)
 (b:Marks D U P S t Z₀ d 40500)
local notation "ι" => algebraMap K L
variable {f e : Option L → List L → L[X]} {u₀ u₁ : I → K}
open Ledger77
variable (book : Ledger U D P S r t u g ix Z₀) (ct : ChartNative47 D) (tp : uh7 D t)
 (eq:Z₀.card=D.n0) {l₀ k₀ : ℚ} (ep:Endpoint D r t u ix l₀ k₀)
include ground ct in
theorem avoidBound (small:4*ix+5242874<=D.W_F) :
 (avoidSet book.d M).card<=300000000:=by
 let A:=M.filter fun v => (book.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card<=book.funds M:=by
  unfold Ledger.funds
  rw [wg4]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A ⊆ M from Finset.filter_subset _ _))
  rw [mul_comm,<- smul_eq_mul,<- Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨k,hk⟩:=(Finset.mem_filter.mp hv).2
  have le:=((book.d (some v)).d.unit k hk).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j => ((book.d (some v)).d.wt j)^2)
   (fun _ _ => Nat.zero_le _) hk)
  exact Nat.pow_le_pow_left le 2
 have money:=book.zcJ ground ct
 have cz:book.charge=0:=by simp [Ledger.charge,book.cz]
 rw [cz] at money
 have hi:=D.hWF_hi
 norm_num [wY] at hi
 have nz:=wvs D
 unfold N47.R N47.H at money
 have m:=Finset.card_union_le A (Finset.univ.image x)
 rw [Finset.card_image_of_injective _ wfr,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A ∪ _).card<=_
 clear * - m money hi nz sm small
 omega
def Offer (c:Plan) (D:ubN) (r t u g:K[X]) (ix h F:ℕ) (l₀ k₀ : ℚ):=
 c.buy F D.n0 D.n1 D.n3 (ucL D t) r.natDegree t.natDegree ix l₀ k₀
  (1476740-l₀-ucL D t) (face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree t.natDegree
   u.natDegree ix (ucL D t) l₀ k₀ g.natDegree h)
def Account (D:ubN) (r t u g:K[X]) (ix h F:ℕ) (l₀ k₀ : ℚ):=
 Line ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) l₀ k₀ (ukG t)
  (Ledger.zbu D t) g.natDegree h ((r.natDegree:ℚ)-k₀) (1476740-l₀-ucL D t) F
  (face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree t.natDegree u.natDegree ix
   (ucL D t) l₀ k₀ g.natDegree h)
include graph ground book ct tp eq ep in
theorem account {i:K} (hi:i ∈ U) (l k:ℕ) (sd:k+(S i).natDegree=r.natDegree)
 (ok:1476740<=Ledger.good D P S t i Z₀+l+ucL D t) :
 Account D r t u g ix book.l (book.funds M) l₀ k₀:=
 (nativeLine ground book graph ct tp eq hi l k sd ok).faceLine ep.1 ep.2.2.1
include graph ground book ct tp eq ep h in
theorem buy77 {i:K} (hi:i ∈ U) (l k:ℕ) (sd:k+(S i).natDegree=r.natDegree)
 (ok:1476740<=Ledger.good D P S t i Z₀+l+ucL D t) (le:l<=D.n0)
 (no : ¬ Ledger.uij D r t u ix (2241+l+ucL D t) k 515)
 (pay:Offer c D r t u g ix book.l (book.funds M) l₀ k₀) :
 Bought c D P S r t ix Z₀ book.d M i l k:=by
 obtain ⟨large,slope⟩:=ep.2.2.2.2.2 _ _ le (by omega) no
 exact Plan.move h (nativeLine ground book graph ct tp eq hi l k sd ok) large slope pay
theorem retain {W T F J:Finset K} (big:5000000000000000<=W.card)
 (sub:T ⊆ W) (low:W.card<=T.card+3007177325)
 (small:F.card<=D.n0*5) (sm:J.card<=300000000) :
 let E:=T \ (F ∪ J)
 E ⊆ W/\W.card<=E.card+5000000000000000/\1000000000<=E.card:=by
 intro E
 have lost:T.card<=E.card+(F ∪ J).card:=by
  have inc:T ⊆ E ∪ (F ∪ J):=by
   intro a ha
   by_cases h:a ∈ F ∪ J
   ·exact Finset.mem_union_right _ h
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
  exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
 have both:=Finset.card_union_le F J
 have lim:=wvs D
 exact ⟨Finset.sdiff_subset.trans sub,by omega,by omega⟩
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
