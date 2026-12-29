import ProximityPrize.SubmissionBinaryLower.LinePayer77PartTriangle
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartBook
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
def mult (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (k:Coord L):=
 if k ∈ Ledger.qjT D t then c.weight ((d k.1).d.wt k.2) else 2*((d k.1).d.wt k.2/5)
def rows (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (k:Coord L):=
 Fintype.card (TriangleT (mult c D t d k) c.T)
def rebate (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (k:Coord L):=
 c.rate*wt d k^2-50000*(6*(rows c D t d k:ℚ))
include h b graph cap in
theorem activeSavings :
 c.saving 70500*(2097152-(D.n0:ℚ)-D.n1-D.n3)+c.saving 100000*D.n3+
  c.saving 40500*((D.n1:ℚ)-ucL D t)<=
   ∑ k ∈ Ledger.qjT D t,rebate c D t d k:=by
 have step (i:I) :
  c.saving 70500*(1-(zero D i:ℚ)-one D i-three D i)+c.saving 100000*three D i+
  c.saving 40500*((one D i:ℚ)-pilot D t i)<=
  if i ∈ Ledger.zCT D t then rebate c D t d (target D i) else 0:=by
  have hc:=cap i
  have e:=graph.clear i
  split
  ·next hi =>
    have nz:=(Finset.mem_filter.mp hi).2
    have key:target D i ∈ Ledger.qjT D t:=Finset.mem_image_of_mem _ hi
    have div:5 ∣ (d (some (x i))).d.wt [y D i]:=
     ((d (some (x i))).d.unit _ (b.key i hi)).2
    have pay (v:ℕ) (lo:40500<=v) (up:v<=100000) (dv:5 ∣ v)
     (sm:(v:ℚ)<=wt d (target D i)) :
     c.saving v<=rebate c D t d (target D i):=by
     unfold rebate rows mult
     rw [if_pos key,le_sub_iff_add_le']
     exact (Plan.discounted h lo up dv (Nat.cast_le.mp sm) div)
    rcases (show D.k i=1\/D.k i=2\/D.k i=3 by omega) with hn|hn|hn
    ·norm_num [zero,one,three,pilot,flag,hn,nz.2]
     exact pay 40500 le_rfl (by decide) (by decide) (b.first i hi hn)
    ·norm_num [zero,one,three,pilot,flag,hn,nz.2]
     apply pay 70500 (by decide) (by decide) (by decide)
     rw [b.second i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)]
     norm_num
    norm_num [zero,one,three,pilot,flag,hn,nz.2]
    apply pay 100000 (by decide) le_rfl (by decide)
    rw [b.last i hi hn]
    norm_num
  ·next hi =>
    simp only [Ledger.zCT,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    by_cases f:D.k i=0
    ·simp [zero,one,three,pilot,flag,f]
    have dry:t.eval (BinaryIRSProfile.domain i)=0:=by by_contra z;exact hi ⟨f,z⟩
    have oo:D.k i=1:=by by_contra z;exact e (by omega) dry
    simp [zero,one,three,pilot,flag,oo,dry]
 have q:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => step i
 simp only [<- Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
  <- Nat.cast_sum,qK8,qRQ,qOl,qlf,Finset.sum_const,Finset.card_univ,
  BinaryIRSProfile.card_index,nsmul_eq_mul,mul_one] at q
 rw [Ledger.qjT,Finset.sum_image (zoo D).injOn]
 simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_ofNat] using q
include h b graph cap ground in
theorem rowCount :
 50000*(6*((((∑ k ∈ sites d M,rows c D t d k) +
  D.n0*Fintype.card (TriangleT c.cl c.T)+ucL D t*Fintype.card (TriangleT 40000 c.T)):ℕ):ℚ))<=
  c.cost (funds d M) D.n0 D.n1 D.n3 (ucL D t):=by
 have cash:=(activeSavings h graph cap b).trans
  (Finset.sum_le_sum_of_subset_of_nonneg (contains b ground) (by
   intro k hk nk
   have u:=(d k.1).d.unit k.2 (Finset.mem_sigma.mp hk).2
   unfold rebate rows mult
   rw [if_neg nk]
   exact sub_nonneg.mpr (Plan.plain u c)))
 have cap0:=h.clHead
 have fund:=h.funding
 have cut:=h.cutHi
 have single:=h.single
 unfold Plan.weight at fund single
 have a:0 < c.cl:=by
  have:=h.lo
  have ct:(c.cut:ℚ)<=14000:=by exact_mod_cast cut
  have pos:(1:ℚ)<=c.cl:=by linear_combination this/5+2*ct/5
  exact_mod_cast pos
 have p:=Plan.triBound h a (by omega)
 have q:=Plan.triBound h (m:=40000) (by decide) le_rfl
 have f:=(moments d M 0 0).1
 unfold rebate at cash
 simp only [Finset.sum_sub_distrib,<- Finset.mul_sum,f] at cash
 unfold Plan.cost
 push_cast
 linear_combination cash+50000*mul_le_mul_of_nonneg_right p (Nat.cast_nonneg D.n0) +
  50000*mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (ucL D t))
def score (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (i:K) (v:Option L):=
 ∑ k ∈ (d v).d.keys.filter ((d v).scored i),mult c D t d ⟨v,k⟩
include h b ground cap in
theorem credit (i:K) (hi:i ∈ U) :
 2*((reward d M i:ℚ)-c.cut*Ledger.good D P S t i Z₀)<=
  5*((∑ v ∈ places M,score c D t d i v:ℕ):ℚ):=by
 have point (k:Coord L) (hk:k ∈ sites d M) :
  2*(hit d i k*wt d k)<=5*(hit d i k*mult c D t d k) +
   (if k ∈ Ledger.qjT D t then 2*c.cut*hit d i k else 0):=by
  have div:=((d k.1).d.unit k.2 (Finset.mem_sigma.mp hk).2).2
  have val:2*(d k.1).d.wt k.2<=5*mult c D t d k+(if k ∈ Ledger.qjT D t then 2*c.cut else 0):=by
   unfold mult Plan.weight
   have:=h.multiple
   split <;> omega
  unfold hit wt
  split
  ·split at val <;> simp only [*,if_pos,if_neg,mul_one,one_mul,add_zero] <;> exact_mod_cast val
  simp only [zero_mul,mul_zero,ite_self,add_zero,le_refl]
 have q:=Finset.sum_le_sum point
 rw [<- Finset.mul_sum,(moments d M i i).2.1,Finset.sum_add_distrib,<- Finset.mul_sum,
  <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (contains b ground),
  Ledger.qjT,Finset.sum_image (zoo D).injOn,<- Finset.mul_sum] at q
 have eq:(∑ k ∈ sites d M,hit d i k*mult c D t d k)=
  ((∑ v ∈ places M,score c D t d i v:ℕ):ℚ):=by
  unfold sites active score hit
  simp only [Finset.sum_sigma,Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp_all only [one_mul,zero_mul,Nat.cast_zero,not_true_eq_false,not_false_eq_true]
 rw [eq] at q
 have hits:(∑ z ∈ Ledger.zCT D t,hit d i (target D z))<=(Ledger.good D P S t i Z₀:ℚ):=by
  rw [<- Ledger.fits_sum]
  refine le_trans (Finset.sum_le_sum (fun z hz => b.fits i hi z hz)) ?_
  rw [<- Nat.cast_sum]
  exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
 linear_combination q+2*mul_le_mul_of_nonneg_left hits (Nat.cast_nonneg c.cut)
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
