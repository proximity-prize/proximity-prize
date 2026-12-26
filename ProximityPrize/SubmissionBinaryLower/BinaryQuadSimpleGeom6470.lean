import ProximityPrize.SubmissionBinaryLower.BinaryQuadTilt6470
/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
open BinaryQuadGeneric6470 (global_cost local_cost)
open BinaryQuadGeneric6470 (qlb_le_exact)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open BinaryQuadModel6470 (Model)
open BinaryQuadMultipliers6470 (mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem rank_aux (p:Plan) (μ k:ℕ):rankKerD (μ-k) (p.s-2)≤ rankKerD μ p.s:=
 (rankKerD_mono_left (p.s-2) (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (Nat.sub_le _ _))
private theorem fee (p:Plan) (k T H:ℕ) (hd:p.d≤p.m) (ht:H≤ T) (hh:H≤197):
  localSize (mult p.m p.d p.knee k) p.s 1 T-localSize (mult p.m p.d p.knee k-k) (p.s-2) 1 (T-H) ≤
   (rankFee p k:ℤ)*(T+1)+(rankKerD (p.m+(p.knee-1)*p.d) (p.s-2):ℤ)*((197+p.s+2*(p.m+(p.knee-1)*p.d):ℕ):ℤ):=by
 let μ:=mult p.m p.d p.knee k
 let a:=rankKerD (μ-k) (p.s-2)
 have μmax:μ≤p.m+(p.knee-1)*p.d:=mult_le p.m p.d p.knee k hd
 have A:a≤ rankKerD (p.m+(p.knee-1)*p.d) (p.s-2):=
  rankKerD_mono_left (p.s-2) ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) (p.s-2)
 have LL:localMoment (μ-k) (p.s-2)+a*H≤ rankKerD (p.m+(p.knee-1)*p.d) (p.s-2)*(197+p.s+2*(p.m+(p.knee-1)*p.d)):=by
  have h₁:(p.s-2)+2*(μ-k)+H≤197+p.s+2*(p.m+(p.knee-1)*p.d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(rankFee p k:ℤ)=(rankKerD μ p.s:ℤ)-a:=by
  rw[rankFee_eq]
  exact Nat.cast_sub (rank_aux p μ k)
 have LC:(localMoment (μ-k) (p.s-2):ℤ)+a*H≤
   (rankKerD (p.m+(p.knee-1)*p.d) (p.s-2):ℤ)*((197+p.s+2*(p.m+(p.knee-1)*p.d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)≤ localMoment μ p.s:=Int.natCast_nonneg _
 change localSize μ p.s 1 T-localSize (μ-k) (p.s-2) 1 (T-H)≤_
 unfold localSize
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H≤ p.T) (hh:H≤197) (k:E→ℕ)
  (surplus:p.delta+(∑ i,(rankFee p (k i):ℚ))/((N:ℚ)*(p.m*p.m:ℕ)) <
   ((varsKerDExact wY p.W p.s:ℚ)-varsKerDExact wY (p.W-WF) (p.s-2))/((N:ℚ)*(p.m*p.m:ℕ))):
  (∑ i,(localSize (mult p.m p.d p.knee (k i)) p.s 1 p.T -
   localSize (mult p.m p.d p.knee (k i)-k i) (p.s-2) 1 (p.T-H))) <
   sourceSize wY p.W p.s 1 p.T-sourceSize wY (p.W-WF) (p.s-2) 1 (p.T-H):=by
 have mpos:0<p.m:=by have:=ok.knee;omega
 have mm:(0:ℚ)<((p.m*p.m:ℕ):ℚ):=by exact_mod_cast Nat.mul_pos mpos mpos
 have npos:(0:ℚ)<(N:ℚ)*(p.m*p.m:ℕ):=mul_pos (by norm_num[N]) mm
 have paid:=mul_lt_mul_of_pos_right surplus npos
 rw[add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
 have strict:=mul_lt_mul_of_pos_right paid (by positivity:(0:ℚ)< p.T+1)
 have slack:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)≤ p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p (k i) p.T H ok.dcap ht hh)
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have localQ:(∑ i,((localSize (mult p.m p.d p.knee (k i)) p.s 1 p.T -
   localSize (mult p.m p.d p.knee (k i)-k i) (p.s-2) 1 (p.T-H)):ℤ):ℚ) ≤
   (∑ i,(rankFee p (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (p.m+(p.knee-1)*p.d) (p.s-2):ℚ)*((197+p.s+2*(p.m+(p.knee-1)*p.d):ℕ):ℚ):=by
  have hq:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at hq ⊢
  nlinarith only[hq]
 have gc:(gMoment wY p.W p.s:ℚ)≤(varsKerDExact wY p.W p.s:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast global_cost p.W p.s
 have cof:(varsKerDExact wY (p.W-WF) (p.s-2):ℚ)*(p.T-H+1)≤
   (varsKerDExact wY (p.W-WF) (p.s-2):ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have cm:(0:ℚ)≤ gMoment wY (p.W-WF) (p.s-2):=by positivity
 have lossOK:=ok.cost
 unfold loss at lossOK
 push_cast at lossOK
 have sc:((sourceSize wY p.W p.s 1 p.T-sourceSize wY (p.W-WF) (p.s-2) 1 (p.T-H):ℤ):ℚ) =
   (varsKerDExact wY p.W p.s:ℚ)*(p.T+1)-gMoment wY p.W p.s-
   ((varsKerDExact wY (p.W-WF) (p.s-2):ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) (p.s-2)):=by
  unfold sourceSize
  push_cast [Nat.cast_sub ht]
  ring
 apply (Int.cast_lt (R:=ℚ)).mp
 rw[sc]
 push_cast at localQ ⊢
 simp only[Nat.cast_mul] at strict slack
 nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
theorem from_plan {u₀ u₁:I→K} (f:Model u₀ u₁) (seed:mixed 1 f.F≤197)
  (p:Plan) (ok:Valid p) (S:Finset I)
  (lo:p.lo≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤ p.hi) 
  (many:A≤S.card) (profile:(∑ i∈S,((2*f.k i-1:ℕ):ℚ))≤(((f.WF:ℚ)/wY)-1)*wY+1):
  ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤ degree p ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤ height p) ∧
   ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY→A≤ Az.card →
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
    evalContact (evalZContact f.F z) P=0→triEval (f.F.coeff 1) z P≠0→triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have pos:(0:ℚ)< wY:=by decide
 have wf:f.WF≤ p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
 have ww:=wf.trans ok.space
 have span:=spatial n p ok.knee ok.points ok.corners ok.span ok.scale f.k S _ lo hi many profile
 have mpos:0<p.m:=by have:=ok.knee;omega
 have hQ:=qlb_le_exact p.W 2 p.m p.s f.WF mpos ww
  (show (f.WF:ℚ)/wY*wY≤ f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(rankFee p (f.k i):ℚ))/((N:ℚ)*(p.m*p.m:ℕ)) <
   ((varsKerDExact wY p.W p.s:ℚ)-varsKerDExact wY (p.W-f.WF) (p.s-2))/((N:ℚ)*(p.m*p.m:ℕ)):=by
  change _≤((varsKerDExact wY p.W p.s:ℚ)-varsKerDExact wY (p.W-f.WF) (p.s-2))/((N:ℚ)*p.m*p.m) at hQ
  rw[show (N:ℚ)*p.m*p.m=(N:ℚ)*(p.m*p.m:ℕ) by push_cast;ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F≤ p.T:=seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
 have cg:p.W/(wY-1)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
 have cl:p.s+2*(p.m+(p.knee-1)*p.d)≤ p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
 exact BinaryQuadTilt6470.resultant_bound_at A f p.m p.s p.d p.knee p.W p.T p.WFhi ok.dcap ok.ord
  wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load

end ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470
#print axioms ProximityPrize.SubmissionBinaryLower.BinaryQuadSimple6470.from_plan
