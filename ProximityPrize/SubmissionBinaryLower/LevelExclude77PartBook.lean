import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartBounds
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
open Count77
structure Book (D : ubN) (U : Finset K) (P S : K → K[X]) (r t : K[X]) (ix : ℕ)
 (C:Finset I) (d:Option L->uc7) (M:Finset L) (mark:ℕ):Prop
 extends Marks D U P S t C d mark where
 self : ∀ i ∈ U,tally d M i i+2*Ledger.good D P S t i C ≤ wkd D S t ix i+4*(D.n0+D.n1)
 cross : ∀ i ∈ U,∀ j ∈ U,i ≠ j->tally d M i j+r.natDegree ≤ width S t ix i j
variable (graph : udI D U P S r t u g ix loss) (ground : Ground M U D P S r t u g)
 (cap : ∀ i,D.k i ≤ 3) (lo : ∀ i ∈ C,D.k i=0)
include graph ground cap lo in
theorem regularBook (b:Ledger U D P S r t u g ix C):Book D U P S r t ix C b.d M 40500:=
 ⟨makeMarks cap lo b.mark b.mark13,fun i hi => (b.right ground i hi).2,b.pair graph ground⟩
include graph ground cap lo in
theorem taperBook (b:Taper44 U D P S r t u g ix C):Book D U P S r t ix C b.d M 44000:=
 ⟨makeMarks cap lo b.mark b.mark13,fun i hi => (b.right ground i hi).2,b.pair graph ground⟩
def span (D:ubN) (r t:K[X]) (ix:ℕ):=3*(r.natDegree+t.natDegree+ix)+2*(2241+D.n0+ucL D t)
def size (D:ubN) (r t:K[X]) (ix:ℕ):=H D+4*(D.n0+D.n1)+span D r t ix
def edge (z:ℕ) (ce rate:ℤ):ℚ:=1000000000000*ce-1000000000*rate*(z:ℚ)
def penalty (p a:ℚ) (y l j:ℕ):ℚ:=
 (81000000000000-600000000000*p-20000000*(a-70500*p))*((y:ℚ)-1476740+l+j)
variable {mark : ℕ} (b : Book D U P S r t ix C d M mark) {l : K → ℕ}
 (fits : ∀ i ∈ U,1476740 ≤ Ledger.good D P S t i C+l i+ucL D t/\l i ≤ D.n0)
 {p a gain:ℚ} {ce rate:ℤ}
 (hp:0<=p) (ha:0<=a) (le:a<=100000*p) (hg:gain<=(100000*p-a)^2)
 (below : ∀ i ∈ U,Ledger77.Below D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t)
  (l i) (S i).natDegree (Ledger.good D P S t i C) (funds d M) (reward d M i) p a mark gain ce rate)
include graph ground cap b hp ha le hg below in
theorem pair77 (i:K) (hi:i ∈ U) (j:K) (hj:j ∈ U) (ne:i ≠ j) :
 Count77.gram (sites d M) (wuS77 d D t p a) i j +
  (penalty p a (Ledger.good D P S t i C) (l i) (ucL D t) +
   penalty p a (Ledger.good D P S t j C) (l j) (ucL D t))/2<=edge (Ledger.bad D) ce rate:=by
 have bil:=zoq77 b.toMarks graph ground cap i hi j hj hp ha le hg
 have ij:=Nat.cast_le (α:=ℚ) |>.mpr (b.cross i hi j hj ne)
 have x1:=below i hi
 have x2:=below j hj
 unfold width at ij
 unfold Ledger77.Below Ledger77.bill at x1 x2
 unfold charge fee at bil
 unfold edge Ledger.bad penalty
 push_cast at ij ⊢
 linear_combination bil+100000000000000*ij+(x1+x2)/2
include graph ground cap b hp ha le hg below fits in
theorem top77 (i:K) (hi:i ∈ U) :
 Count77.gram (sites d M) (wuS77 d D t p a) i i +
  penalty p a (Ledger.good D P S t i C) (l i) (ucL D t)<=edge (Ledger.bad D) ce rate +
  unit77*((size D r t ix:ℚ)-2*1478981-1048575):=by
 have bil:=zoq77 b.toMarks graph ground cap i hi i hi hp ha le hg
 have ij:tally d M i i+r.natDegree+2*1478981<=size D r t ix+2*(S i).natDegree+t.natDegree+ix:=by
  have bd:=b.self i hi
  have sd:=(graph.base i hi).2.1
  have ok:=fits i hi
  unfold wkd cover at bd
  unfold size span
  clear * - bd sd ok
  omega
 have nat:=Nat.cast_le (α:=ℚ) |>.mpr ij
 have x1:=below i hi
 unfold Ledger77.Below Ledger77.bill at x1
 unfold charge fee at bil
 unfold edge Ledger.bad penalty unit77
 push_cast at nat ⊢
 linear_combination bil+100000000000000*nat+x1
theorem save77 {y l j:ℕ} (fits:1476740<=y+l+j) (pc:p<=22) (ac:a<=70500*p+8000) :
 0<=penalty p a y l j/\(1477517 < y->52100000000000000<=penalty p a y l j):=by
 have k:(67640000000000:ℚ)<=81000000000000-600000000000*p-20000000*(a-70500*p):=by
  linear_combination 600000000000*pc+20000000*ac
 have h:(1476740:ℚ)<=(y:ℚ)+l+j:=by exact_mod_cast fits
 unfold penalty
 refine ⟨mul_nonneg (le_trans (by norm_num) k) (by linear_combination h),?_⟩
 intro hi
 have yb:(1477518:ℚ)<=(y:ℚ)+l+j:=by exact_mod_cast (show 1477518<=y+l+j by omega)
 have e:(778:ℚ)<=(y:ℚ)-1476740+l+j:=by linear_combination yb
 exact le_trans (by norm_num) (mul_le_mul k e (by norm_num) (le_trans (by norm_num) k))
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
