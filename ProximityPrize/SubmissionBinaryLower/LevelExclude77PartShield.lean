import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartNative
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartWindows0
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartWindows1
import ProximityPrize.SubmissionBinaryLower.G3Ledger77
import ProximityPrize.SubmissionBinaryLower.G4Ledger77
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
variable {ix loss : ℕ} {C : Finset I} {M : Finset L} {d : Option L → uc7}
open Ledger77 Count77
def Wide (D:ubN) (r t:K[X]) (ix w:ℕ):=
 100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  100*(w:ℚ)+268*((D.n0:ℚ)+D.n1+D.n3)
theorem widthEq {w:ℕ}:Wide D r t ix w ↔
 100*size D r t ix<=100*w+268*Ledger.bad D:=by
 have wf:=D.hWF_lo
 norm_num [wY] at wf
 have h:1048574<=D.W_F:=by omega
 rw [<- Nat.cast_le (α:=ℚ)]
 unfold Wide size N47.H span Ledger.bad
 push_cast [h]
 constructor <;> intro a <;> linear_combination a
def Guard (D:ubN) (r t:K[X]) (ix mark:ℕ) (l ds yy F E:ℚ):Prop:=
 ∀ (w z:ℕ) (ce rate h:ℤ) (p gain:ℚ),Window w ce rate h 0 z->
  0<=h->h<=8000->2<=p->p<=22->gain<=(100000*p-(70500*p+h))^2->
  0<=rate->100000<=1000*ce-rate*z->1000*ce<=52000000->
  Wide D r t ix w->Ledger.bad D<=z->
  ¬ Below D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t) l ds yy F E p
   (70500*p+h) mark gain ce rate
variable {mark : ℕ} {l k : K → ℕ} {back boost cut h extra l₀ k₀ : ℚ}
 (graph:udI D U P S r t u g ix loss) (ground:Ground M U D P S r t u g)
 (cap : ∀ i,D.k i ≤ 3) (b:Book D U P S r t ix C d M mark)
 (big:limit+1 < U.card)
 (fits : ∀ i ∈ U,1476740 ≤ Ledger.good D P S t i C+l i+ucL D t/\l i ≤ D.n0)
 (floor : ∀ i ∈ U,l₀ ≤ l i/\40*k₀+27*l i ≤ 40*(k i:ℚ)+27*l₀)
 (accounts : ∀ i ∈ U,Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree
  u.natDegree ix back (ucL D t) (l i) (k i) boost cut g.natDegree h (S i).natDegree
  (Ledger.good D P S t i C) (funds d M) (reward d M i) extra)
include graph ground cap b big fits floor accounts in
theorem guard (ln:0<=l₀) :
 let ds:=(r.natDegree:ℚ)-k₀
 let yy:=1476740-l₀-ucL D t
 let E:=face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree t.natDegree u.natDegree ix
  (ucL D t) l₀ k₀ g.natDegree h
 Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l₀ k₀ boost cut g.natDegree h ds yy (funds d M) E extra/\
 Guard D r t ix mark l₀ ds yy (funds d M) E:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0 < U.card by omega)
 refine ⟨(accounts i hi).faceCost l₀ k₀ ln,?_⟩
 intro w z ce rate off p gain win h0 h1 hp pc hg rp price high wide small below
 have card:(targets D).card+Ledger.bad D<=2097152:=by
  have le:(targets D).card<=(regular D).card:=Finset.card_image_le
  have eq:=wvs D
  unfold Ledger.bad
  clear * - le eq
  omega
 have bound:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr small) rp
 have nn:=mul_nonneg rp (Int.ofNat_nonneg (Ledger.bad D))
 have witness:=win _ _ _ card (widthEq.mp wide) (Nat.zero_le _) small
 apply not_le.mpr big
 apply cardinality graph ground cap b fits hp pc h0 h1 hg witness (by omega) (by omega)
 intro j hj
 exact (accounts j hj).majorize (floor j hj).1 (floor j hj).2 hp pc
  (le_add_of_nonneg_right (by exact_mod_cast h0)) below
variable {l₁ ds yy F E : ℚ} (safe : Guard D r t ix mark l₁ ds yy F E)
include safe in
theorem Guard.center (ar:Area D) (spanOk:uz2 (H D) D.n0 D.n1 D.n3 (span D r t ix))
 (small:Ledger.bad D<=42000) {p:ℚ} (hp:2<=p) (pc:p<=22) :
 ¬ Below D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t) l₁ ds yy F E
  p (70500*p) mark 0 51500 70:=by
 have top:=ar.ok.2
 have width:Wide D r t ix 4555000:=by
  apply widthEq.mpr
  have ok:=(u9h.uCRD spanOk (by omega)).1 small
  unfold size Ledger.bad
  clear * - ok
  omega
 have cut:=safe _ _ _ _ _ p 0 Windows77.center (by decide) (by decide) hp pc
  (sq_nonneg _) (by decide) (by decide) (by decide) width small
 simpa only [Int.cast_zero,Int.cast_ofNat,add_zero] using cut
def Reject (D:ubN) (r t:K[X]) (ix mark:ℕ) (l ds yy F E:ℚ)
 (w:ℕ) (ce rate:ℤ) (kind:ℕ):=
 Wide D r t ix w->Ledger.bad D<=24100->
  ¬ Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t) l ds yy F E mark ce rate kind
include safe in
theorem Guard.reject {w:ℕ} {ce rate:ℤ} (kind:ℕ)
 (w0:Window w ce rate 0 0 24100) (w1:Window w ce rate 8000 0 24100)
 (rp:0<=rate) (price:100000<=1000*ce-rate*24100) (high:1000*ce<=52000000) :
 Reject D r t ix mark l₁ ds yy F E w ce rate kind:=by
 rintro wide small ⟨p,a,hp,pc,ha,low⟩
 have excl (h:ℤ) (win:Window w ce rate h 0 24100) (hn:0<=h) (hb:h<=8000)
  (e:a=70500*p+h):False:=by
  subst a
  exact safe _ _ _ _ _ p _ win hn hb hp pc (by split;exact sq_nonneg _;exact le_rfl)
   rp price high wide small low
 rcases ha with eq|eq
 ·exact excl _ w0 (by decide) (by decide) (by simpa using eq)
 exact excl _ w1 (by decide) (by decide) (by simpa using eq)
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
