import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartBook
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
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
theorem twoGroups {α β : Type} (V:Finset α) (Q T:Finset β) (inc:T ⊆ Q)
 (f : α->β->ℚ) (y : α->ℕ) {z x:ℕ} {ce rate h:ℤ}
 (slots:Ledger77.Witness z x T.card ce rate h)
 (price:100000<=1000*ce-rate*(z:ℤ))
 (low : ∀ i ∈ V,y i ≤ 1477517->
  (7050000-(h:ℚ))^2*(2097152-(z:ℚ))-(4100000-2*h)*10000000*1477517<=
   Count77.gram T f i i)
 (up : ∀ i ∈ V,Count77.gram Q f i i ≤ edge z ce rate+unit77*((x:ℚ)-2*1478981-1048575))
 (off : ∀ i ∈ V,∀ j ∈ V,i ≠ j->Count77.gram Q f i j ≤ edge z ce rate/\
  (1477517 < y i->1477517 < y j->Count77.gram Q f i j<=-unit77)) :
 V.card<=limit+1:=by
 obtain ⟨N,l,m,e,a,b,p,tn,mm,dl,ml,el,lv⟩:=u9h.window77 slots
 have ds:=Int.cast_le (R:=ℚ) |>.mpr dl
 have ms:=Int.cast_le (R:=ℚ) |>.mpr ml
 have es:=Int.cast_le (R:=ℚ) |>.mpr el
 have ss:(10000:ℚ)<=e:=by exact_mod_cast (show 10000<=e by omega)
 have mx:(m:ℚ)<=800000:=by exact_mod_cast mm
 push_cast at ds ms es
 have top (i : α) (hi:i ∈ V):Count77.gram Q f i i<=(m:ℚ)*unit77:=by
  have bd:=up i hi
  unfold edge at bd
  unfold unit77 at bd ⊢
  linear_combination bd+1000000000*ms
 let A:=V.filter fun i => y i<=1477517
 let B:=V.filter fun i => ¬ y i<=1477517
 have small:A.card<=limit-800000:=by
  apply Count77.scale A Q f T inc tn (d:=(l:ℚ)) (s:=(e:ℚ)/10000) (m:=(m:ℚ))
   (a:=a) (b:=b) (p:=p) _ _ mx
  ·intro i hi
   obtain ⟨mem,hits⟩:=Finset.mem_filter.mp hi
   rw [mul_comm]
   exact ds.trans (low i mem hits)
  ·exact fun i hi => top i (Finset.mem_filter.mp hi).1
  ·intro i hi j hj ne
   refine le_trans (off i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 ?_
   unfold edge unit77
   linear_combination 1000000000*es
  ·push_cast
   exact lv
  ·linear_combination ss/10000
 have big:B.card<=800001:=by
  apply Count77.high B Q f
  ·intro i hi
   exact le_trans (top i (Finset.mem_filter.mp hi).1)
    (mul_le_mul_of_nonneg_right mx (by norm_num [unit77]))
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (off i im j jm ne).2 (not_le.mp ip) (not_le.mp jp)
 have partition:A.card+B.card=V.card:=Finset.card_filter_add_card_filter_not ..
 unfold limit at *
 omega
variable {mark : ℕ} (graph : udI D U P S r t u g ix loss) (ground : Ground M U D P S r t u g)
 (cap : ∀ i,D.k i ≤ 3) (b:Book D U P S r t ix C d M mark) {l:K->ℕ}
 (fits : ∀ i ∈ U,1476740 ≤ Ledger.good D P S t i C+l i+ucL D t/\l i ≤ D.n0)
def BoundAt (D:ubN) (P S:K->K[X]) (r t:K[X]) (ix:ℕ) (C:Finset I)
 (d:Option L->uc7) (M:Finset L) (l:K->ℕ) (mark:ℕ) (ce rate:ℤ)
 (p a gain:ℚ) (i:K):=
 Ledger77.Below D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t)
  (l i) (S i).natDegree (Ledger.good D P S t i C) (funds d M) (reward d M i) p a mark gain ce rate
include graph ground cap b fits in
theorem cardinality {p gain:ℚ} {ce rate h:ℤ} (hp:2<=p) (pc:p<=22)
 (h0:0<=h) (h1:h<=8000) (hg:gain<=(100000*p-(70500*p+h))^2)
 (slots:Ledger77.Witness (Ledger.bad D) (size D r t ix) (targets D).card ce rate h)
 (price:100000<=1000*ce-rate*(Ledger.bad D:ℤ)) (maxPrice:1000*ce-rate*(Ledger.bad D:ℤ)<=52000000)
 (below : ∀ i ∈ U,BoundAt D P S r t ix C d M l mark ce rate p (70500*p+h) gain i) :
 U.card<=limit+1:=by
 have h0' : (0:ℚ)<=h:=by exact_mod_cast h0
 have h1' : (h:ℚ)<=8000:=by exact_mod_cast h1
 have pos:0<=p:=le_trans (by norm_num) hp
 have ha:0<=70500*p+h:=by positivity
 have ac:70500*p+h<=70500*p+(8000:ℚ):=by linear_combination h1'
 have le:70500*p+h<=100000*p:=by linear_combination h1' + 29500*hp
 have sub:targets D ⊆ sites d M:=
  (Finset.image_mono (target D) (regSub graph)).trans (contains b.toMarks ground)
 have cut:=Int.cast_le (R:=ℚ) |>.mpr maxPrice
 push_cast at cut
 have saving (i:K) (hi:i ∈ U):=save77 (fits i hi).1 pc ac
 unfold BoundAt at below
 refine twoGroups U _ _ sub (wuS77 d D t p (70500*p+h)) (fun i => Ledger.good D P S t i C)
  slots price (fun i hi small => diagonal b.toMarks graph i hi small p h h1') ?_ ?_
 ·intro i hi
  have up:=top77 graph ground cap b (l:=l) fits pos ha le hg below i hi
  linear_combination up+(saving i hi).1
 intro i hi j hj ne
 have pair:=pair77 graph ground cap b (l:=l) pos ha le hg below i hi j hj ne
 constructor
 ·linear_combination pair+((saving i hi).1+(saving j hj).1)/2
 intro hhi hhj
 unfold edge at pair
 unfold unit77
 linear_combination pair+((saving i hi).2 hhi+(saving j hj).2 hhj)/2+1000000000*cut
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
