import ProximityPrize.SubmissionBinaryLower.LinePayer77PartMarks
import ProximityPrize.SubmissionBinaryLower.LinePayer77PartVanish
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
open ucb udo ucV ucT.Weighted BCHKSSubstitutionVanish
abbrev MotionAt:=∀ B:Box,B.w=1048575->Motion L B
structure PathData (D : ubN) (r t : K[X]) (ix : ℕ) (Z₀ : Finset I)
 (d:Option L->uc7) (M:Finset L) (u₀ u₁ : I->K) (q:ℕ)
 (E:Finset K) (P₀ : K->K[X]) (ρ : K->K) (T:K->Finset I)
 (G:K->L[X]) (N:MotionAt):Prop where
 degrees : ∀ B bw,(N B bw).e=r.natDegree/\(N B bw).k=r.natDegree+t.natDegree+ix
 motion : ∀ B bw,∀ a ∈ E,let n:=N B bw
  let z:=ι (a^q)
  let A:=(P₀ a).map ι
  A.natDegree<=1048575/\G a ∣ n.cut z/\IsCoprime (G a) n.u/\
  IsCoprime (G a) n.v/\G a ∣ n.v*A-n.num z
 avoid : ∀ a ∈ E,∀ x ∈ avoidSet d M,IsCoprime (X-C x) (G a)
 matched : ∃ f e,Grid D t f e u₀ u₁/\
  ∀ a ∈ E,Check d D t Z₀ f e u₀ u₁ M (ρ a) (ι (a^q)) ((P₀ a).map ι) (T a)
def Bought (c:Plan) (D:ubN) (P S:K->K[X]) (r t:K[X]) (ix:ℕ) (Z₀ : Finset I)
 (d:Option L->uc7) (M:Finset L) (i:K) (l k:ℕ):=
 c.buy (funds d M) D.n0 D.n1 D.n3 (ucL D t) r.natDegree t.natDegree ix l k
  (Ledger.good D P S t i Z₀) (reward d M i)
variable {E : Finset K} {q : ℕ} {P₀ : K → K[X]} {Az : K → Finset I} {ρ : K → K}
 {T:K->Finset I} {G:K->L[X]} {N:MotionAt}
include h graph ground cap b in
theorem gate77 (dry : ∀ i,t.eval (BinaryIRSProfile.domain i)=0->d (some (x i))=uc7.blank)
 (zeros : ∀ i,D.k i=0->i ∈ Z₀) (eq:Z₀.card=D.n0)
 (hq:q=1\/q=2) (big:1000000000 ≤ E.card) (real : ∀ a ∈ E,ρ a ∈ U)
 (path:PathData D r t ix Z₀ d M u₀ u₁ q E P₀ ρ T G N)
 (paid : ∀ a ∈ E,Bought c D P S r t ix Z₀ d M (ρ a) (T a).card (G a).natDegree) :
 FamilyPayment u₀ u₁ q E P₀ Az (0x3f8f6dbbef4a0000*q):=by
 obtain ⟨f,e,pm,across⟩:=path.matched
 let p:=centers c D t d M Z₀ f e u₀ u₁
 let k:=r.natDegree+t.natDegree+ix
 have cost:50000*(6*(wk0 c.T p:ℚ))<=c.cost (funds d M) D.n0 D.n1 D.n3 (ucL D t):=by
  unfold p
  rw [countCenters eq]
  exact rowCount h graph ground cap b
 obtain ⟨W,bound,dim⟩:=Plan.dimension (r:=r.natDegree) (k:=k) h cost
 unfold k at bound
 rw [Nat.cast_add,Nat.cast_add] at bound
 let B:=Plan.box h W r.natDegree k
 let n:Motion L B:={ N B rfl with m:=c.m }
 have cols:wk0 B.T p+Fintype.card (we8 n.m n.cap B.w)<Fintype.card (Col B):=by
  have deg:=path.degrees B rfl
  have ce:n.cap=W+c.T*r.natDegree+c.d*k:=by
   change W+c.T*(N B rfl).e+c.d*(N B rfl).k=_
   rw [deg.1,deg.2]
  rw [ce]
  exact dim
 have size:q*B.T < Fintype.card K:=by
  have:=Finset.card_le_univ E
  have:=h.upper
  change q*c.T < _
  rcases hq with rfl|rfl <;> omega
 have zero : ∀ y:Col B->L,Meets p y->tests y n.matrix->∀ a ∈ E,
  wer y (ι (a^q)) ((P₀ a).map ι)=0:=by
  intro y ok tests a ha
  obtain ⟨pd,cut,cu,cv,gap⟩:=path.motion B rfl a ha
  exact vanish77 h ground cap b dry n rfl rfl (real a ha) (across a ha) ok tests
   (G a) pd cut cu cv gap (path.avoid a ha) ((paid a ha) W bound).1
 obtain ⟨Q,qn,qd,ht,wt,van,mark⟩:=ug2.gate p n q (by omega) cols size E P₀ zero
 have room:W+c.head*Z₀.card+12000*(singles D t).card<=c.budget:=by
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<E.card by omega)
  have rr:=((paid a ha) W bound).2
  have eq1:(D.n1:ℚ)-ucL D t=(singles D t).card:=by
   rw [sub_eq_iff_eq_add]
   exact_mod_cast (singlesCount D t).symm
  rw [eq1,<- eq] at rr
  exact_mod_cast rr
 exact Plan.deficit h hq room qn qd ht wt van (marks77 h graph ground cap b zeros pm mark)
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
