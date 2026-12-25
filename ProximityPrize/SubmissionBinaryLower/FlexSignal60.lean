import ProximityPrize.SubmissionBinaryLower.FlexScale60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
def need60 (D:KerD45Data) (T:K[X]) (ℓ:ℕ):ℝ:=1477620-(ℓ:ℝ)-Tloss47 D T
theorem signalOne60 {ℓ:ℕ} {c p q:K[X]} {A B:K[X]}
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:1477620≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
  need60 D T ℓ≤∑j:I,((if (μ A).eval (point j)=ι (D.y j)*(μ B).eval (point j)
      then badgeLow D T j else 0:ℕ):ℝ):=by
  let J:=fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)
  have u:(1477620:ℝ)≤(J.card:ℝ)+ℓ+Tloss47 D T:=by exact_mod_cast many
  refine le_trans (b:=(J.card:ℝ)) (by unfold need60;linarith only[u]) ?_
  rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i; exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
  refine Finset.sum_le_sum fun i _=>?_
  by_cases hi:i∈J
  ·obtain ⟨hf,hk⟩:=Finset.mem_sdiff.mp hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hf
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   have eq:(μ A).eval (point i)=ι (D.y i)*(μ B).eval (point i):=by
      change (A.map ι).eval _=_*(B.map ι).eval _
      rw[point,eval_map_apply,eval_map_apply,←map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   have k:D.k i≠0:=fun h=>hk (Finset.mem_filter.mpr ⟨m,h⟩)
   have gg:2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0:=by
    by_cases h:2≤D.k i
    ·exact .inl h
    exact .inr ⟨by omega,tn⟩
   rw[ite_eq_left hi,ite_eq_left eq,badgeLow,ite_eq_left gg];norm_num
  ·rw[ite_eq_right hi];exact Nat.cast_nonneg _
structure Joined60 (D:KerD45Data) (T r U:K[X]) (ℓ:ℕ) (P Q:ι'→ L[X]):Prop where
  signal:∀i,need60 D T ℓ≤∑j:I,(wage P Q (target D) (marksLow D T) (some (point j)) i:ℝ)
  cop:∀i,IsCoprime (μ r) (Q i)
  det:∀i j,μ r∣P i*Q j-Q i*P j
  val:∀i,∃C₀ M:L[X],IsCoprime (μ r) C₀∧IsCoprime (μ r) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ r)^4*(μ U)*M
  rc:IsCoprime r Ndom
  detT:∀i j,μ T∣P i*Q j-Q i*P j
  valT:∃G:L[X],G∣μ T∧∀i,∃C₀ M:L[X],IsCoprime (μ T) C₀∧IsCoprime (μ T) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ T)^4*G*M
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
theorem signal60 (j:Joined60 D T r U ℓ t.P t.Q):
  (Fintype.card (↥t.labels):ℝ)*need60 D T ℓ≤ massK t.W (wage t.P t.Q (target D) (marksLow D T)):=by
  rw[massK,Finset.sum_comm]
  have b (i:↥t.labels):need60 D T ℓ≤∑x∈places t.W,(wage t.P t.Q (target D) (marksLow D T) x i:ℝ):=by
   rw[on_grid t.inc _ (by rw[wage,Nat.cast_zero]) (fun x n=>by simp[wage,off_marksLow D T n])]
   exact j.signal i
  have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact m
