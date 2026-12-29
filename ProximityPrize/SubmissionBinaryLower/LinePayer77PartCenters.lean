import ProximityPrize.SubmissionBinaryLower.LinePayer77PartRows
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
def past (a:uc7) (k:List L):=a.d.keys.filter fun j => j.length < k.length/\
 ∀ P:L[X],keyMatches k P->keyMatches j P
theorem before (a:uc7) {i:K} {k:List L} (hit0:a.scored i k) :
 (a.d.keys.filter (a.scored i)).filter (fun j => j.length < k.length)=past a k:=by
 ext j
 simp only [past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hj,_,p⟩,le⟩
  refine ⟨hj,le,?_⟩
  intro s hh m
  let u:Fin k.length:=⟨m.val,m.isLt.trans le⟩
  exact (hh u).trans ((hit0.2 u).symm.trans (p m))
 rintro ⟨hj,le,match0⟩
 exact ⟨⟨hj,hit0.1,match0 _ hit0.2⟩,le⟩
theorem firstKey (a:uc7) (v:L):past a [v]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k hk
 obtain ⟨mem,le,_⟩:=Finset.mem_filter.mp hk
 have:=List.length_pos_iff.mpr (a.d.pos k mem)
 change k.length < 1 at le
 omega
def pilots (D:ubN) (t:K[X]):=Finset.univ.filter fun i:I =>
 D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
def singles (D:ubN) (t:K[X]):=Finset.univ.filter fun i:I =>
 D.k i=1/\t.eval (BinaryIRSProfile.domain i)≠0
theorem singlesCount (D:ubN) (t:K[X]):(singles D t).card+ucL D t=D.n1:=by
 unfold singles ucL ubN.n1
 have eq:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i => D.k i=1)
  (fun i => t.eval (BinaryIRSProfile.domain i)=0)
 simp only [Finset.filter_filter] at eq
 rw [add_comm]
 exact eq
abbrev Index77 (D:ubN) (t:K[X]) (d:Option L->uc7) (M:Finset L) (Z₀ : Finset I):=
 ↥(sites d M) ⊕ (↥Z₀ ⊕ ↥(pilots D t))
def centers (c:Plan) (D:ubN) (t:K[X]) (d:Option L->uc7) (M:Finset L) (Z₀ : Finset I)
 (f e:Option L->List L->L[X]) (u₀ u₁ : I->K):Index77 D t d M Z₀->Center L:=
 Sum.elim (fun a =>
  let v:=a.val.1
  let k:=a.val.2
  ⟨v,f v k,e v k,(past (d v) k).card,∑ j ∈ past (d v) k,mult c D t d ⟨v,j⟩,mult c D t d a.val⟩)
  (Sum.elim (fun i => Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) c.cl)
   (fun i => Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 40000))
theorem countCenters (eq:Z₀.card=D.n0) :
 wk0 c.T (centers c D t d M Z₀ f e u₀ u₁)=
  (∑ k ∈ sites d M,rows c D t d k) +
  D.n0*Fintype.card (TriangleT c.cl c.T)+ucL D t*Fintype.card (TriangleT 40000 c.T):=by
 rw [wk0,Fintype.sum_sum_type,Fintype.sum_sum_type]
 have a1 : ∀ k:sites d M,(centers c D t d M Z₀ f e u₀ u₁ (.inl k)).m=mult c D t d k:=by intro k;simp only [centers,Sum.elim_inl]
 have a2 : ∀ i:Z₀,(centers c D t d M Z₀ f e u₀ u₁ (.inr (.inl i))).m=c.cl:=by intro i;simp only [centers,Sum.elim_inl,Sum.elim_inr,Mark]
 have a3 : ∀ i:pilots D t,(centers c D t d M Z₀ f e u₀ u₁ (.inr (.inr i))).m=40000:=by intro i;simp only [centers,Sum.elim_inl,Sum.elim_inr,Mark]
 simp_rw [a1,a2,a3]
 have pc:(pilots D t).card=ucL D t:=rfl
 rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,
  Fintype.card_coe,smul_eq_mul,smul_eq_mul,eq,pc,<- add_assoc]
 rw [add_left_inj,add_left_inj]
 exact Finset.sum_attach (sites d M) (rows c D t d)
def jet (A:L[X]):Option L->L[X]
 | none => reflect 1048575 A
 | some v => taylor v A
def Across (d:Option L->uc7) (f e:Option L->List L->L[X]) (M:Finset L)
 (i:K) (z:L) (A:L[X]):Prop:=
 ∀ v ∈ places M,∀ k ∈ (d v).d.keys,(d v).scored i k->
  (X:L[X])^((past (d v) k).card+1) ∣ jet A v-(f v k+C z*e v k)
variable {i : K} {z : L} {A : L[X]} {B : Box} {y₀ : Col B → L}
theorem through (ok:Meets (centers c D t d M Z₀ f e u₀ u₁) y₀)
 (hit0:Across d f e M i z A) (v:Option L) (hv:v ∈ places M) :
 (X:L[X])^(score c D t d i v) ∣ (fiber y₀ v z).eval (jet A v):=by
 apply Order.eval (h:=((d v).d.keys.filter ((d v).scored i)).card)
 apply ug2.path (fun j => mult c D t d ⟨v,j⟩) List.length (fun k => f v k+C z*e v k)
  (jet A v) (fiber y₀ v z) ((d v).d.keys.filter ((d v).scored i))
 ·intro j hj k hk he
  have a1:=(Finset.mem_filter.mp hj).2.2
  have a2:=(Finset.mem_filter.mp hk).2.2
  refine List.ext_get he ?_
  intro l hj' hk'
  exact (a1 ⟨l,hj'⟩).symm.trans (a2 ⟨l,hk'⟩)
 intro k hk
 obtain ⟨mem,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw [before _ s]
 have mem' : (⟨v,k⟩ : Coord L) ∈ sites d M:=Finset.mem_sigma.mpr ⟨hv,mem⟩
 have row:=ok (.inl ⟨⟨v,k⟩,mem'⟩) z
 simp only [centers,Sum.elim_inl,Center.atZ] at row
 exact ⟨row,hit0 v hv k mem s⟩
theorem atGrid {i:I} {m:ℕ} (hit0:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (ok:Rows (fiber y₀ (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m) :
 (X:L[X])^m ∣ (fiber y₀ (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber y₀ (some (x i)) z) (taylor (x i) A) 0 0:=fun j => by simp
 rw [<- Nat.zero_add m]
 apply (n.step ok ?_).eval
 rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit0]
 simp [Center.atZ,Mark]
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
