import ProximityPrize.SubmissionBinaryLower.TiltedT36407
set_option Elab.async false

-- merged module TiltedT3Budget6407
section Merged_TiltedT3Budget6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model mult)
open B6407HybridP64 (A BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def loss (p : Plan) : ℕ :=
  varsKerDExact wY p.W 8*(p.W/(wY-1)) + N*rankKerD (40+4*p.d) 8*(1757+8+2*(40+4*p.d))

def degree (p : Plan) : ℕ := (2*p.W+8*(p.WFhi-2*(wY-1)))/wY

def height (p : Plan) : ℕ := 2*p.T+8*1757

structure Valid (p : Plan) : Prop where
  span : p.lo<p.hi
  dcap : p.d≤40
  scale : 0<p.scale
  positive : 0<p.delta
  upper : p.hi*wY≤p.WFhi
  space : p.WFhi≤p.W
  globalCap : p.W/(wY-1)+1757≤p.T
  localCap : 8+2*(40+4*p.d)+1757≤p.T
  cost : (loss p:ℚ)≤p.delta*N*1600*p.T
  load : p.W+p.d*(p.WFhi-(wY-1))<(2*40+7*p.d)*A
  points : checkPoints p=true
  corners : Corners p

private theorem global_cost (W s : ℕ) :
    gMoment wY W s≤varsKerDExact wY W s*(W/(wY-1)) := by
  unfold gMoment
  rw [←global_moment _ _ _ (by decide)]
  calc (∑ e : KerDIdx wY W s,grade e.1) ≤ ∑ _e : KerDIdx wY W s,W/(wY-1) :=
    Finset.sum_le_sum fun e _ => global_grade_le _ _ _ (by decide) e
  _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]

private theorem local_cost (m s : ℕ) : localMoment m s≤rankKerD m s*(s+2*m) := by
  rw [←local_moment]
  calc (∑ e : LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e : LocalBasisIdx m s,(s+2*m) :=
    Finset.sum_le_sum fun e _ => local_grade_le _ _ e
  _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]

private theorem rank_aux (μ k : ℕ) : rankKerD (μ-k) 6≤rankKerD μ 8 :=
  (rankKerD_mono_left 6 (Nat.sub_le μ k)).trans (rankKerD_mono_right μ (by decide))

private theorem fee (d k T H : ℕ) (hd : d≤40) (ht : H≤T) (hh : H≤1757) :
    localSize (mult 40 d k) 8 1 T-localSize (mult 40 d k-k) 6 1 (T-H) ≤
      (rankFee d k:ℤ)*(T+1)+rankKerD (40+4*d) 8*(1757+8+2*(40+4*d)) := by
  let μ := mult 40 d k
  let a := rankKerD (μ-k) 6
  have μmax : μ≤40+4*d := by
    unfold μ mult
    have h := Nat.mul_le_mul_right d (Nat.sub_le 5 (min k 5))
    omega
  have A : a≤rankKerD (40+4*d) 8 :=
    (rank_aux μ k).trans (rankKerD_mono_left _ μmax)
  have L := local_cost (μ-k) 6
  have LL : localMoment (μ-k) 6+a*H≤rankKerD (40+4*d) 8*(1757+8+2*(40+4*d)) := by
    have h₁ : 6+2*(μ-k)+H≤1757+8+2*(40+4*d) := by omega
    have h₂ := Nat.mul_le_mul A h₁
    rw [Nat.mul_add] at h₂
    exact (Nat.add_le_add_right L _).trans h₂
  have e : (rankFee d k:ℤ)=(rankKerD μ 8:ℤ)-a := Nat.cast_sub (rank_aux μ k)
  have LC : (localMoment (μ-k) 6:ℤ)+a*H≤
      (rankKerD (40+4*d) 8:ℤ)*(1757+8+2*(40+4*d)) := by exact_mod_cast LL
  have nn : (0:ℤ)≤localMoment μ 8 := Int.natCast_nonneg _
  change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)≤_
  unfold localSize
  rw [e,Nat.cast_sub ht]
  dsimp only [a] at LC ⊢
  simp only [Nat.cast_one,one_mul]
  nlinarith only [LC,nn]

theorem graded {E : Type*} [Fintype E] (n : Fintype.card E=N) (p : Plan) (ok : Valid p)
    (WF H : ℕ) (ht : H≤p.T) (hh : H≤1757) (k : E → ℕ)
    (surplus : p.delta+(∑ i,(rankFee p.d (k i):ℚ))/((N:ℚ)*1600) <
      ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-WF) 6)/((N:ℚ)*1600)) :
    (∑ i,(localSize (mult 40 p.d (k i)) 8 1 p.T -
      localSize (mult 40 p.d (k i)-k i) 6 1 (p.T-H))) <
      sourceSize wY p.W 8 1 p.T - sourceSize wY (p.W-WF) 6 1 (p.T-H) := by
  have npos : (0:ℚ)<(N:ℚ)*1600 := by norm_num [N]
  have paid := mul_lt_mul_of_pos_right surplus npos
  rw [add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
  have strict := mul_lt_mul_of_pos_right paid (by positivity : (0:ℚ)<p.T+1)
  have slack := mul_le_mul_of_nonneg_left
    (show (p.T:ℚ)≤p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
  have lc := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset E)) =>
    fee p.d (k i) p.T H ok.dcap ht hh)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
  have localQ : (∑ i,((localSize (mult 40 p.d (k i)) 8 1 p.T -
      localSize (mult 40 p.d (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) ≤
      (∑ i,(rankFee p.d (k i):ℚ))*(p.T+1)+(N:ℚ)*rankKerD (40+4*p.d) 8*(1757+8+2*(40+4*p.d)) := by
    have hq := (Int.cast_le (R:=ℚ)).mpr lc
    push_cast at hq ⊢
    nlinarith only [hq]
  have gc : (gMoment wY p.W 8:ℚ)≤(varsKerDExact wY p.W 8:ℚ)*(p.W/(wY-1):ℕ) := by
    exact_mod_cast global_cost p.W 8
  have cof : (varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T-H+1)≤
      (varsKerDExact wY (p.W-WF) 6:ℚ)*(p.T+1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have cm : (0:ℚ)≤gMoment wY (p.W-WF) 6 := by positivity
  have lossOK := ok.cost
  unfold loss at lossOK
  push_cast at lossOK
  have sc : ((sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
      (varsKerDExact wY p.W 8:ℚ)*(p.T+1)-gMoment wY p.W 8-
      ((varsKerDExact wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) 6) := by
    unfold sourceSize
    push_cast [Nat.cast_sub ht]
    ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw [sc]
  push_cast at localQ ⊢
  nlinarith only [strict,slack,lossOK,localQ,gc,cof,cm]

theorem from_plan {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤1757)
    (p : Plan) (ok : Valid p) (r : I → ℕ) (S : Finset I) (g : ℚ)
    (lo : p.lo≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤p.hi) (gl : 8≤g) (gu : g≤top ((f.WF:ℚ)/wY))
    (geom : Profile f.k r S ((f.WF:ℚ)/wY) g) :
    ∃ R : BiPoly (Polynomial K), R≠0 ∧ R.natDegree≤degree p ∧
      (∀ j a,((R.coeff j).coeff a).natDegree≤height p) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I), P.natDegree≤wY → A≤Az.card →
        (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
        evalContact (evalZContact f.F z) P=0 → triEval (f.F.coeff 1) z P≠0 → triEval R z P=0 := by
  have n : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  have pos : (0:ℚ)<wY := by decide
  have wf : f.WF≤p.WFhi := by
    exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
  have ww := wf.trans ok.space
  have span := spatial n p ok.points ok.corners ok.span ok.scale f.k r S _ g lo hi gl gu geom
  have hQ := B6402ProfileSecant.vquotLbQ_le_exact p.W 2 40 8 f.WF (by decide) ww
    (show (f.WF:ℚ)/wY*wY≤f.WF by rw [div_mul_cancel₀ _ pos.ne'])
  have hs : p.delta+(∑ i,(rankFee p.d (f.k i):ℚ))/((N:ℚ)*1600) <
      ((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*1600) := by
    change _≤((varsKerDExact wY p.W 8:ℚ)-varsKerDExact wY (p.W-f.WF) 6)/((N:ℚ)*40*40) at hQ
    rw [show (N:ℚ)*40*40=(N:ℚ)*1600 by ring] at hQ
    exact span.trans_le hQ
  have ht : mixed 1 f.F≤p.T := seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
  have cg : p.W/(wY-1)≤p.T-mixed 1 f.F+1 :=
    (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
  have cl : 8+2*(40+4*p.d)≤p.T-mixed 1 f.F+1 :=
    (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
  exact B6407WeightedQuadratic.resultant_bound f 40 8 p.d p.W p.T p.WFhi ok.dcap (by decide)
    wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load

def Priced (p : Plan) : Prop :=
  max (height p:ℚ) (B6407HybridP64.arklibBoundPowQ 1 (degree p) (height p))≤1000000000000000000 ∧
  degree p≤99950 ∧ height p<2^192

def Covers (l u : ℚ) : Prop :=
  ∀ c : ℚ, l≤c → c≤u → ∃ p : Plan, Valid p ∧ Priced p ∧ p.lo≤c ∧ c≤p.hi

theorem cover_leaf (p : Plan) (ok : Valid p) (price : Priced p) : Covers p.lo p.hi :=
  fun _ lo hi => ⟨p,ok,price,lo,hi⟩

theorem join {l p u : ℚ} (left : Covers l p) (right : Covers p u) : Covers l u := by
  intro c low high
  rcases le_total c p with mid | mid
  · exact left c low mid
  · exact right c mid high

theorem labels_of_cover (cover : Covers (10485748/1048575) (74448821/4194300))
    {u₀ u₁ : I → K} (f : Model u₀ u₁) (seed : mixed 1 f.F≤1757)
    (r : I → ℕ) (fits : Finset I) (g : ℚ)
    (lo : (10485748:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤74448821/4194300)
    (gl : 8≤g) (gu : g≤top ((f.WF:ℚ)/wY)) (geom : Profile f.k r fits ((f.WF:ℚ)/wY) g)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (matchP : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (nonzero : ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    (S.card:ℚ)≤1000000000000000000 := by
  obtain ⟨p,ok,price,l,u⟩ := cover _ lo hi
  obtain ⟨R,ne,rb,cap,zero⟩ := from_plan f seed p ok r fits g l u gl gu geom
  apply le_trans _ price.1
  exact B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
    (fun z hz => zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
    many (fun z hz i hi => by simpa only [pow_one] using matchP z hz i hi) bad

theorem scalar_of_cover (cover : Covers (10485748/1048575) (74448821/4194300))
    {u : I → K} (f : Model u (fun _ => 0)) (seed : mixed 1 f.F≤1757)
    (r : I → ℕ) (fits : Finset I) (g : ℚ)
    (lo : (10485748:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤74448821/4194300)
    (gl : 8≤g) (gu : g≤top ((f.WF:ℚ)/wY)) (geom : Profile f.k r fits ((f.WF:ℚ)/wY) g)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(Az P).card)
    (matchP : ∀ P∈S,∀ i∈Az P,P.eval (BinaryIRSProfile.domain i)=u i)
    (onF : ∀ z P,P∈S → evalContact (evalZContact f.F z) P=0)
    (nonzero : ∀ z P,P∈S → triEval (f.F.coeff 1) z P≠0) :
    S.card≤99950 := by
  obtain ⟨p,ok,price,l,v⟩ := cover _ lo hi
  obtain ⟨R,ne,rb,cap,zero⟩ := from_plan f seed p ok r fits g l v gl gu geom
  have fieldSize : Fintype.card K=2^192 := BF64.card_ext3
  have room : (∅ : Finset K).card+height p<Fintype.card K := by
    rw [fieldSize,Finset.card_empty,zero_add]
    exact price.2.2
  have card := B6402ScalarEquation.count R ne _ cap ∅ room S (fun z _ P hP =>
    zero z P _ (deg P hP) (many P hP)
      (fun i hi => by simpa using matchP P hP i hi) (onF z P hP) (nonzero z P hP))
  exact card.trans (rb.trans price.2.1)

end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_TiltedT3Budget6407

-- merged module Binary6407TiltedRow0
section Merged_Binary6407TiltedRow0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p0 : Plan := ⟨(10485748/1048575),(458227191/44739200),2,119958553,10739700,1645831,10000000000,46091111032000,(13535410371/1000000000000),⟨1244097225,174652780,196180558,2,1801355610,1833647277,2,5381947⟩⟩
theorem checked0 : checkPoints p0=true := by decide +kernel
theorem corners0 : Corners p0 := by unfold Corners; decide +kernel
theorem valid0 : Valid p0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked0,corners0⟩ <;> decide +kernel
theorem priced0 : Priced p0 := by unfold Priced; decide +kernel
theorem cover0 : Covers (10485748/1048575) (458227191/44739200) := cover_leaf p0 valid0 priced0
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow0

-- merged module Binary6407TiltedRow1
section Merged_Binary6407TiltedRow1
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p1 : Plan := ⟨(458227191/44739200),(22696571/2164800),2,119450649,10993652,46926568,10000000000,45212857088000,(474373101/1000000000000),⟨71428574,2,71428574,2,909523812,1016666669,2,17857145⟩⟩
theorem checked1 : checkPoints p1=true := by decide +kernel
theorem corners1 : Corners p1 := by unfold Corners; decide +kernel
theorem valid1 : Valid p1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked1,corners1⟩ <;> decide +kernel
theorem priced1 : Priced p1 := by unfold Priced; decide +kernel
theorem cover1 : Covers (458227191/44739200) (22696571/2164800) := cover_leaf p1 valid1 priced1
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow1

-- merged module Binary6407TiltedRow2
section Merged_Binary6407TiltedRow2
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p2 : Plan := ⟨(22696571/2164800),(23145371/2182400),2,119196697,11120628,149713043,10000000000,45212857088000,(37165591/250000000000),⟨2,2,2,2,838095241,1016666669,2,17857145⟩⟩
theorem checked2 : checkPoints p2=true := by decide +kernel
theorem corners2 : Corners p2 := by unfold Corners; decide +kernel
theorem valid2 : Valid p2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked2,corners2⟩ <;> decide +kernel
theorem priced2 : Priced p2 := by unfold Priced; decide +kernel
theorem cover2 : Covers (22696571/2164800) (23145371/2182400) := cover_leaf p2 valid2 priced2
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow2

-- merged module Binary6407TiltedRow3
section Merged_Binary6407TiltedRow3
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p3 : Plan := ⟨(23145371/2182400),(1439693231/134217600),0,118587919,11247604,9433623,10000000000,41006666611200,(1634260519/1000000000000),⟨2457291669,351041669,351041669,2,2,776041669,2,77604169⟩⟩
theorem checked3 : checkPoints p3=true := by decide +kernel
theorem corners3 : Corners p3 := by unfold Corners; decide +kernel
theorem valid3 : Valid p3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked3,corners3⟩ <;> decide +kernel
theorem priced3 : Priced p3 := by unfold Priced; decide +kernel
theorem cover3 : Covers (23145371/2182400) (1439693231/134217600) := cover_leaf p3 valid3 priced3
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow3

-- merged module Binary6407TiltedRow4
section Merged_Binary6407TiltedRow4
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p4 : Plan := ⟨(1439693231/134217600),(24536651/2236960),0,118587919,11501556,4569281,10000000000,41006666611200,(421756671/125000000000),⟨2457291669,351041669,351041669,2,2,776041669,2,77604169⟩⟩
theorem checked4 : checkPoints p4=true := by decide +kernel
theorem corners4 : Corners p4 := by unfold Corners; decide +kernel
theorem valid4 : Valid p4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked4,corners4⟩ <;> decide +kernel
theorem priced4 : Priced p4 := by unfold Priced; decide +kernel
theorem cover4 : Covers (1439693231/134217600) (24536651/2236960) := cover_leaf p4 valid4 priced4
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow4

-- merged module Binary6407TiltedRow5
section Merged_Binary6407TiltedRow5
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p5 : Plan := ⟨(24536651/2236960),(200277797/16777200),0,118587919,12517363,1905655,10000000000,41006666611200,(323605231/40000000000),⟨2,2,2,2,2,776041669,2,77604169⟩⟩
theorem checked5 : checkPoints p5=true := by decide +kernel
theorem corners5 : Corners p5 := by unfold Corners; decide +kernel
theorem valid5 : Valid p5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked5,corners5⟩ <;> decide +kernel
theorem priced5 : Priced p5 := by unfold Priced; decide +kernel
theorem cover5 : Covers (24536651/2236960) (200277797/16777200) := cover_leaf p5 valid5 priced5
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow5

-- merged module Binary6407TiltedRow6
section Merged_Binary6407TiltedRow6
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p6 : Plan := ⟨(200277797/16777200),(38797271/2796200),0,118587919,14548977,403190,10000000000,41006666611200,(19118807139/500000000000),⟨2,2,2,2,2,776041669,2,77604169⟩⟩
theorem checked6 : checkPoints p6=true := by decide +kernel
theorem corners6 : Corners p6 := by unfold Corners; decide +kernel
theorem valid6 : Valid p6 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked6,corners6⟩ <;> decide +kernel
theorem priced6 : Priced p6 := by unfold Priced; decide +kernel
theorem cover6 : Covers (200277797/16777200) (38797271/2796200) := cover_leaf p6 valid6 priced6
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow6

-- merged module Binary6407TiltedRow7
section Merged_Binary6407TiltedRow7
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
def p7 : Plan := ⟨(38797271/2796200),(74448821/4194300),0,118587919,18612206,161143,10000000000,41006666611200,(23918290633/250000000000),⟨2,2,2,2,2,776041669,2,77604169⟩⟩
theorem checked7 : checkPoints p7=true := by decide +kernel
theorem corners7 : Corners p7 := by unfold Corners; decide +kernel
theorem valid7 : Valid p7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,checked7,corners7⟩ <;> decide +kernel
theorem priced7 : Priced p7 := by unfold Priced; decide +kernel
theorem cover7 : Covers (38797271/2796200) (74448821/4194300) := cover_leaf p7 valid7 priced7
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedRow7

-- merged module Binary6407TiltedCover
section Merged_Binary6407TiltedCover
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
namespace ProximityPrize.SubmissionBinaryLower.B6407TiltedT3
theorem cover : Covers (10485748/1048575) (74448821/4194300) := (join (join (join cover0 cover1) (join cover2 cover3)) (join (join cover4 cover5) (join cover6 cover7)))
end ProximityPrize.SubmissionBinaryLower.B6407TiltedT3

end Merged_Binary6407TiltedCover
