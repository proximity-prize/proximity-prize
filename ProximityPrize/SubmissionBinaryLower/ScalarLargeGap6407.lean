import ProximityPrize.SubmissionBinaryLower.DensityCover6407
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402OrderProfile B6402MixedDegree B6402ResidualGap B6402PrimarySystem
open B6402LinearCertificate B6402PriceRows BinaryWeightedMultiplicity
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6402EndpointBudget B6402DimensionBudget
open BinaryLargeGap (profileBase profileBase2 slab slab1b slab2 maxGap profile valid_profile valid_profile2 worst_gap)
open P64Caps.Weighted BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def soundScalarTicket (gapLo : ℕ) (t : Ticket) : Bool :=
  let p := t.plan
  decide (p.q=1 ∧ 0<p.m ∧ t.d≤p.m ∧ 1≤p.s ∧ p.lo<p.hi ∧ p.hi*wY≤p.WFhi ∧
    p.WFhi≤p.W ∧ p.s*5+5+1*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap ∧
    (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) ∧
    p.W+p.s*(p.WFhi-(wY-1))≤t.WP ∧ t.WP/wY≤t.B ∧ t.B≤8320 ∧ p.cap≤10000000000)

def Covers1a (l u : ℚ) : Prop :=
  ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) → (∀ r∈profileBase.toList,lhs r x≤r.bound) →
    l≤x 22 → x 22≤u →
    ∃ t : Ticket, soundScalarTicket 20972 t=true ∧
      t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d 5 x

def Covers1b (l u : ℚ) : Prop :=
  ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) → (∀ r∈profileBase.toList,lhs r x≤r.bound) →
    (2/5:ℚ)≤x 0+x 1 → l≤x 22 → x 22≤u →
    ∃ t : Ticket, soundScalarTicket 20972 t=true ∧
      t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d 5 x

def Covers2 (l u : ℚ) : Prop :=
  ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) → (∀ r∈profileBase2.toList,lhs r x≤r.bound) →
    l≤x 22 → x 22≤u →
    ∃ t : Ticket, soundScalarTicket 27000 t=true ∧
      t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d 5 x

theorem leaf1a (t : Ticket) (valid : soundScalarTicket 20972 t=true) (lw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d 5) true=true) :
    Covers1a t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied⟩

theorem leaf1b (t : Ticket) (valid : soundScalarTicket 20972 t=true) (lw : Weights)
    (lc : certifies 23 (slab1b t.plan.lo t.plan.hi) lw (target t.plan t.d 5) true=true) :
    Covers1b t.plan.lo t.plan.hi := by
  intro x nn rows hd low high
  have supplied (r : Row) (hr : r ∈ (slab1b t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab1b,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied⟩

theorem leaf2 (t : Ticket) (valid : soundScalarTicket 27000 t=true) (lw : Weights)
    (lc : certifies 23 (slab2 t.plan.lo t.plan.hi) lw (target t.plan t.d 5) true=true) :
    Covers2 t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab2 t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab2,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied⟩

theorem join1a {l p u : ℚ} (left : Covers1a l p) (right : Covers1a p u) : Covers1a l u := by
  intro x nn rows low high
  rcases le_total (x 22) p with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem join1b {l p u : ℚ} (left : Covers1b l p) (right : Covers1b p u) : Covers1b l u := by
  intro x nn rows hd low high
  rcases le_total (x 22) p with middle | middle
  · exact left x nn rows hd low middle
  · exact right x nn rows hd middle high

theorem join2 {l p u : ℚ} (left : Covers2 l p) (right : Covers2 p u) : Covers2 l u := by
  intro x nn rows low high
  rcases le_total (x 22) p with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

private theorem count_ticket (gapLo : ℕ) {u : I → K} (f : B6402HardFactor.Model u (fun _ => 0) 1)
    (seed : mixed 1 f.F≤5) (x : Fin 23 → ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cval : x 22*wY=f.WF) (t : Ticket) (ticket : soundScalarTicket gapLo t=true)
    (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi) (L : holds t.plan t.d 5 x)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(Az P).card)
    (agree : ∀ P∈S,∀ i∈Az P,P.eval (BinaryIRSProfile.domain i)=u i)
    (onF : ∀ z P,P∈S → evalContact (evalZContact f.F z) P=0)
    (lower : ∀ P∈S,(gapLo:ℤ)≤G_val f.WF f.k (Az P)) :
    S.card≤8320 := by
  classical
  simp only [soundScalarTicket,decide_eq_true_eq] at ticket
  obtain ⟨qe,pm,dm,ps,span,wcap,wW,cap,load,wp,Bcap,db,hb⟩ := ticket
  let p := t.plan
  change t.d≤p.m at dm
  have hlow : 5≤mixed 1 f.F := by simpa only [mul_one] using quartic_lower 1 f.F f.quartic
  have hEq : mixed 1 f.F=5 := le_antisymm seed hlow
  let T := p.cap-p.s*5
  change p.s*5+5+1*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap at cap
  simp only [Nat.one_mul] at cap
  have ht : 5≤T := by omega
  have tcap : T+p.s*5=p.cap := Nat.sub_add_cancel (by omega)
  have wf : f.WF≤p.WFhi := by
    have base := (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg wY)).trans wcap
    rw [cval] at base
    exact_mod_cast base
  have gc : 1*(p.W/(wY-1))≤T-5+1 := by
    have c := le_max_left (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))
    simp only [Nat.one_mul]; omega
  have lc i : 1*(p.s+2*mult p.m t.d (f.k i))≤T-5+1 := by
    have e : mult p.m t.d (f.k i)≤p.m+2*t.d := by
      unfold mult
      have b := Nat.mul_le_mul_right t.d (Nat.sub_le 3 (min (f.k i) 3))
      change (3-min (f.k i) 3)*t.d≤3*t.d at b
      apply (Nat.add_le_add_left b _).trans
      clear * - dm; omega
    have c := le_max_right (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))
    simp only [Nat.one_mul]; omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have paid := weighted_paid p t.d f.WF 5 T f.k hk x counts pm tcap ht (wf.trans wW) wf low high span cval.le L
  rw [show p.q=1 from qe,←hEq] at paid
  have weightLoad : (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*((f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)) := by
    have sub : (f.WF:ℤ)-(wY-1:ℕ)-(gapLo:ℤ)≤(p.WFhi:ℤ)-(wY-1:ℕ)-(gapLo:ℤ) := by omega
    exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left sub (Int.natCast_nonneg t.d)) _)
  obtain ⟨G,proper,gW,gT,_,each⟩ := resultant_for_slot (by decide : 1<wY) ps (by rw [hEq]; exact ht) dm
    BinaryIRSProfile.domain (linePow u (fun _=>0) 1) (B6407HybridP64.linePow_natDegree_le _ _ _)
    f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
    (by rw [hEq]; exact gc) (fun i => by rw [hEq]; exact lc i) paid
    ((f.WF:ℤ)-(wY-1:ℕ)) (gapLo:ℤ) (maxGap p) weightLoad
  let R := resultant f.F G 1 p.s
  have original := weightedSupportDegree_resultant_le f.F G wY f.WF p.W 1 p.s f.fw.le gW (by simpa using f.lower)
  have before : weightedSupportDegree R wY≤p.W+p.s*(f.WF-(wY-1)) := by simpa only [R,Nat.one_mul] using original
  have room : weightedSupportDegree R wY≤t.WP :=
    before.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right wf _)) _).trans wp)
  have rb : R.natDegree≤t.B := by
    have ne : R.coeff R.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper
    have e := (coeffWeight_le_of_ne R wY R.natDegree ne).trans room
    apply le_trans _ Bcap
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm R.natDegree]
    exact (Nat.le_add_left _ _).trans e
  have seedCap : ∀ j a, ((R.coeff j).coeff a).natDegree≤T+p.s*5 := by
    have degOf {F : ContactPoly (Polynomial K)} {h : ℕ} (mix : mixed 1 F≤h) :
        ∀ j a b,(((F.coeff j).coeff a).coeff b).natDegree≤h := by
      intro j a b
      by_cases zero : ((F.coeff j).coeff a).coeff b=0
      · simp [zero]
      · exact (Nat.le_add_right _ _).trans ((mixed_le_iff 1 h F).mp mix j a b zero)
    simpa only [Nat.one_mul] using degZ_resultant_le f.F G 1 p.s 5 T (degOf seed) (degOf gT)
  have boundH : T+p.s*5≤10000000000 := by rw [tcap]; exact hb
  have fieldSize : Fintype.card K=2^192 := BF64.card_ext3
  have hroom : (∅ : Finset K).card + 10000000000<Fintype.card K := by
    rw [fieldSize,Finset.card_empty,zero_add]
    decide
  have cc := B6402ScalarEquation.count R proper 10000000000 (fun j a => (seedCap j a).trans boundH) ∅ hroom S
    (fun z _ P h => by
      have hg : (gapLo:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az P,charge (f.k i) := by
        rw [B6402ProfileMatch.charge_gap]; exact lower P h
      have hi : (f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az P,charge (f.k i)≤maxGap p :=
        (worst_gap f.k (Az P) f.WF f.lower).trans (Int.ofNat_le.mpr (by
          change f.WF-(wY-1)+N≤p.WFhi-(wY-1)+N
          exact Nat.add_le_add_right (Nat.sub_le_sub_right wf _) _))
      exact (each z P (Az P) (deg P h) (many P h)
        (fun i hi => by simpa [B6407HybridP64.eval_linePow] using agree P h i hi) (onF z P h) hg hi).1)
  exact cc.trans (rb.trans db)

theorem scalar_of_cover1a (cover : Covers1a (5242874/1048575) (5512000/1048575))
    {u : I → K} (f : B6402HardFactor.Model u (fun _ => 0) 1)
    (seed : mixed 1 f.F≤5) (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY)
    (hi : (f.WF:ℚ)/wY≤5512000/1048575)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(Az P).card)
    (agree : ∀ P∈S,∀ i∈Az P,P.eval (BinaryIRSProfile.domain i)=u i)
    (onF : ∀ z P,P∈S → evalContact (evalZContact f.F z) P=0)
    (gap : ∀ P∈S,20972≤G_val f.WF f.k (Az P)) :
    S.card≤8320 := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨P,h⟩ := empty
    let x := profile f.k (Az P) f.WF
    have source : ∀ r∈profileBase.toList,lhs r x≤r.bound := by
      apply valid_profile f.k (Az P) f.WF (many P h)
      rw [B6402ProfileMatch.charge_gap]; exact gap P h
    have nonneg j : 0≤x j := by
      change 0≤profile f.k (Az P) f.WF j; unfold profile BinaryLargeGap.profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt,ite_true]
    have cw : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    obtain ⟨t,ok,a,b,L⟩ := cover x nonneg source (by rwa [cval]) (by rwa [cval])
    exact count_ticket 20972 f seed x counts cw t ok a b L S Az deg many agree onF gap
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; decide

theorem scalar_of_cover1b (cover : Covers1b (5512000/1048575) (28/5))
    {u : I → K} (f : B6402HardFactor.Model u (fun _ => 0) 1)
    (seed : mixed 1 f.F≤5) (lo : (5512000:ℚ)/1048575≤(f.WF:ℚ)/wY)
    (hi : (f.WF:ℚ)/wY≤28/5)
    (hd : 2*2097152≤5*(count f.k 0+count f.k 1))
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(Az P).card)
    (agree : ∀ P∈S,∀ i∈Az P,P.eval (BinaryIRSProfile.domain i)=u i)
    (onF : ∀ z P,P∈S → evalContact (evalZContact f.F z) P=0)
    (gap : ∀ P∈S,20972≤G_val f.WF f.k (Az P)) :
    S.card≤8320 := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨P,h⟩ := empty
    let x := profile f.k (Az P) f.WF
    have source : ∀ r∈profileBase.toList,lhs r x≤r.bound := by
      apply valid_profile f.k (Az P) f.WF (many P h)
      rw [B6402ProfileMatch.charge_gap]; exact gap P h
    have nonneg j : 0≤x j := by
      change 0≤profile f.k (Az P) f.WF j; unfold profile BinaryLargeGap.profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt,ite_true]
    have cw : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    have hdQ : (2/5:ℚ)≤x 0+x 1 := by
      have c0 : x 0=(count f.k 0:ℚ)/N := counts 0
      have c1 : x 1=(count f.k 1:ℚ)/N := counts 1
      rw [c0, c1]
      have : (2:ℚ)*2097152≤5*((count f.k 0:ℚ)+(count f.k 1:ℚ)) := by exact_mod_cast hd
      change (2/5:ℚ)≤(count f.k 0:ℚ)/2097152+(count f.k 1:ℚ)/2097152
      linarith
    obtain ⟨t,ok,a,b,L⟩ := cover x nonneg source hdQ (by rwa [cval]) (by rwa [cval])
    exact count_ticket 20972 f seed x counts cw t ok a b L S Az deg many agree onF gap
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; decide

theorem scalar_of_cover2 (cover : Covers2 (5242874/1048575) (28/5))
    {u : I → K} (f : B6402HardFactor.Model u (fun _ => 0) 1)
    (seed : mixed 1 f.F≤5) (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY)
    (hi : (f.WF:ℚ)/wY≤28/5)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(Az P).card)
    (agree : ∀ P∈S,∀ i∈Az P,P.eval (BinaryIRSProfile.domain i)=u i)
    (onF : ∀ z P,P∈S → evalContact (evalZContact f.F z) P=0)
    (gap : ∀ P∈S,27000≤G_val f.WF f.k (Az P)) :
    S.card≤8320 := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨P,h⟩ := empty
    let x := profile f.k (Az P) f.WF
    have source : ∀ r∈profileBase2.toList,lhs r x≤r.bound := by
      apply valid_profile2 f.k (Az P) f.WF (many P h)
      rw [B6402ProfileMatch.charge_gap]; exact gap P h
    have nonneg j : 0≤x j := by
      change 0≤profile f.k (Az P) f.WF j; unfold profile BinaryLargeGap.profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt,ite_true]
    have cw : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    obtain ⟨t,ok,a,b,L⟩ := cover x nonneg source (by rwa [cval]) (by rwa [cval])
    exact count_ticket 27000 f seed x counts cw t ok a b L S Az deg many agree onF gap
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; decide

end ProximityPrize.SubmissionBinaryLower.B6407ScalarLargeGap
