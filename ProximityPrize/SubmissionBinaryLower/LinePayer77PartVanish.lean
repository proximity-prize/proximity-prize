import ProximityPrize.SubmissionBinaryLower.LinePayer77PartCenters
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
def avoidSet (d:Option L->uc7) (M:Finset L):=
 M.filter (fun v => (d (some v)).d.keys.Nonempty) ∪ Finset.univ.image x
def token (T:Finset I) (m:ℕ) (v:L):=if v ∈ T.image x then m else 0
def orderAt (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (i:K)
 (T:Finset I):Option L->ℕ
 | none => score c D t d i none
 | some v => score c D t d i (some v)+token T c.cl v+token (pilots D t) 40000 v
theorem tokenSum {T:Finset I} (n:ℕ) (grid:Finset.univ.image x ⊆ M) :
 (∑ v ∈ M,token T n v)=n*T.card:=by
 have sub:T.image x ⊆ M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold token
 rw [<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ wfr,smul_eq_mul,mul_comm]
theorem supported {i:K} {T:Finset I} (v:L) (hv:v ∈ M)
 (pos:0 < orderAt c D t d i T (some v)):v ∈ avoidSet d M:=by
 by_contra ne
 have empty:(d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp
  (fun nn => ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,nn⟩)))
 have none0 (J:Finset I):v ∉ J.image x:=fun hv =>
  ne (Finset.mem_union_right _ (Finset.image_mono x (Finset.subset_univ J) hv))
 simp only [orderAt,score,empty,Finset.filter_empty,Finset.sum_empty,token,if_neg (none0 _),
  add_zero,lt_self_iff_false] at pos
def atZero (a:uc7) (i:K):=
 (∑ k ∈ a.d.keys.filter (a.scored i),(a.d.wt k+4)/5)=0
theorem scoreZero {i:K} {v:Option L} (clear:atZero (d v) i):score c D t d i v=0:=by
 apply Finset.sum_eq_zero
 intro k hk
 have zero:=(Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp clear k hk
 unfold mult Plan.weight
 dsimp only
 split <;> omega
structure Check (d : Option L → uc7) (D : ubN) (t : K[X]) (Z₀ : Finset I)
 (f e:Option L->List L->L[X]) (u₀ u₁ : I->K) (M:Finset L) (i:K) (z:L)
 (A:L[X]) (T:Finset I):Prop where
 across:Across d f e M i z A
 sub:T ⊆ Z₀
 clear : ∀ j ∈ T,D.k j=0/\atZero (d (some (x j))) i
 both : ∀ j ∈ T ∪ pilots D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {i : K} {z : L} {A : L[X]} {T : Finset I} {B : Box} {y₀ : Col B → L}
 (dry : ∀ i,t.eval (BinaryIRSProfile.domain i)=0->d (some (x i))=uc7.blank)
include dry in
theorem localOrder (p:Check d D t Z₀ f e u₀ u₁ M i z A T)
 (test:Meets (centers c D t d M Z₀ f e u₀ u₁) y₀)
 (v:Option L) (hv:v ∈ places M) :
 (X:L[X])^(orderAt c D t d i T v) ∣ (fiber y₀ v z).eval (jet A v):=by
 have step:=through test p.across v hv
 cases v with
 | none => exact step
 | some v =>
  rw [orderAt,token,token]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=wfr he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw [(p.clear _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw [scoreZero (p.clear _ hm).2,Nat.zero_add,Nat.add_zero]
   have row:=test (.inr (.inl ⟨m,p.sub hm⟩)) z
   simp only [centers,Sum.elim_inr,Sum.elim_inl] at row
   exact atGrid (p.both _ (Finset.mem_union_left _ hm)) row
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have blank:atZero (d (some (x m))) i:=by
    rw [dry m (Finset.mem_filter.mp hm).2.2]
    apply Finset.sum_eq_zero;intro k hk;exact False.elim (Finset.notMem_empty _ (Finset.mem_filter.mp hk).1)
   rw [scoreZero blank,Nat.zero_add]
   have row:=test (.inr (.inr ⟨m,hm⟩)) z
   simp only [centers,Sum.elim_inr] at row
   exact atGrid (p.both _ (Finset.mem_union_right _ hm)) row
  ·simpa only [add_zero] using step
include h ground cap b in
theorem enough (hi:i ∈ U) (W k:ℕ) (win:5*(W:ℚ) <
 2*((reward d M i:ℚ)-c.cut*Ledger.good D P S t i Z₀) +
 5*(c.cl*(T.card:ℚ)+40000*ucL D t+c.m*(k:ℚ))) :
 W < orderAt c D t d i T none+(∑ v ∈ M,orderAt c D t d i T (some v))+c.m*k:=by
 have pay:=credit h ground cap b i hi
 have le:W < (∑ v ∈ places M,score c D t d i v)+c.cl*T.card+40000*ucL D t+c.m*k:=by
  apply (Nat.cast_lt (α:=ℚ)).mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  linear_combination (win+pay)/5
 rw [wg4] at le
 simp only [orderAt,Finset.sum_add_distrib,tokenSum _ ground.grid]
 have pc:(pilots D t).card=ucL D t:=rfl
 rw [pc]
 omega
include h ground cap b dry in
theorem vanish77 (N:Motion L B) (bw:B.w=1048575) (m:N.m=c.m)
 (hi:i ∈ U) (p:Check d D t Z₀ f e u₀ u₁ M i z A T)
 (test:Meets (centers c D t d M Z₀ f e u₀ u₁) y₀) (ok:tests y₀ N.matrix)
 (G:L[X]) (pd:A.natDegree<=1048575) (cut:G ∣ N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G ∣ N.v*A-N.num z)
 (ex : ∀ x ∈ avoidSet d M,IsCoprime (X-C x) G)
 (win:5*(B.W:ℚ) < 2*((reward d M i:ℚ)-c.cut*Ledger.good D P S t i Z₀)+
  5*(c.cl*(T.card:ℚ)+40000*ucL D t+c.m*(G.natDegree:ℚ))):wer y₀ z A=0:=by
 refine vanish N y₀ ok z A G (bw.symm ▸ pd) cut cu cv gap M (orderAt c D t d i T)
  (fun x hx pos => ex x (supported x hx pos)) ?_ ?_ ?_
 ·intro x hx
  exact localOrder dry p test (some x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
 ·rw [bw]
  exact localOrder dry p test none (Finset.mem_insert_self _ _)
 rw [m]
 exact enough h ground cap b hi _ _ win
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
