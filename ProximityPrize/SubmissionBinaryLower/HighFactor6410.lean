import ProximityPrize.SubmissionBinaryLower.WeightedResultant
import ProximityPrize.SubmissionBinaryLower.Binary6407Hybrid12
import ProximityPrize.SubmissionBinaryLower.B6407CapSound

/-! Agreement-specialized ArkLib and P64 pricing for 64.10, and the high-height
resultant ticket. Re-exports the `A = 1479542` ArkLib/P64 pricing machinery from
`Binary6407Hybrid12` and `B6407CapSound`. -/

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower

namespace B6410HybridP64
abbrev A : ℕ := B6407HybridP64.A
abbrev arklibBoundPowQ := B6407HybridP64.arklibBoundPowQ
abbrev card_le_of_biPoly_pow := @B6407HybridP64.card_le_of_biPoly_pow
end B6410HybridP64

namespace B6410CapSound
abbrev checkSideP64 := B6407IntFarkas.checkSideP64
abbrev allowance := Binary6407NativeCaps.allowance
abbrev priced_labels := @B6407CapSound.priced_labels
end B6410CapSound

end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6410
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree B6402ResidualGap
open B6402HardFactor BinaryWeightedMultiplicity BCHKSSubstitutionVanish P64Caps.Weighted
open B6410HybridP64 (A)
open B6407HybridP64 (BadOn6407 linePow)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private abbrev m : ℕ := 6000
private abbrev s : ℕ := 4220
private abbrev W : ℕ := 2*m*A-1
private abbrev minWF : ℕ := 5*wY-1
private abbrev maxWF : ℕ := 5872020
private abbrev delay (q : ℕ) : ℕ := q * max (W/(wY-1)) (s+2*m)
private abbrev B : ℕ := (W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q : ℕ) : ℕ := (s+1)*(1902+q)+delay q

theorem source_mono {w xWt yWt d q T : ℕ} (hw : 1<w) (hXY : xWt≤yWt)
    (cap : q*(yWt/(w-1))≤T+1) :
    sourceSize w xWt d q T ≤ sourceSize w yWt d q T := by
  have capX := (Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
  rw [←sourceSize_eq w xWt d q T hw capX,←sourceSize_eq w yWt d q T hw cap]
  apply Int.ofNat_le.mpr
  let lift (e : KerDIdx w xWt d) : KerDIdx w yWt d := by
    refine ⟨e.1,?_⟩
    rcases e with ⟨⟨a,b,c,f⟩,he⟩
    have h := (mem_kerDIdxFinset_iff w xWt d (by omega) a b c f).mp he
    exact (mem_kerDIdxFinset_iff w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
  let incl (e : Slots w xWt d q T) : Slots w yWt d q T := ⟨lift e.1,e.2⟩
  apply Fintype.card_le_of_injective incl
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have ef : e=f := Subtype.ext (congrArg (fun z : Slots w yWt d q T => z.1.val) h)
  subst f
  exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z : Slots w yWt d q T => z.2.val) h))

private theorem local_cofactor {q k : ℕ} (hq : q=1 ∨ q=2) (hk : k≤3) :
    localSize (m-3) (s-1) q (delay q) ≤ localSize (m-k) (s-1) q (delay q) := by
  rcases hq with rfl | rfl <;> interval_cases k <;> decide +kernel

private def surplus (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q) - sourceSize wY (W-minWF) (s-1) q (delay q)
    - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem scalar {q H : ℕ} (hq : q=1 ∨ q=2) (hH : 111*q+1≤H) : 0<surplus q H := by
  have start : 0<surplus q (111*q+1) := by
    rcases hq with rfl | rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have slope_nonneg : 0≤slope := by decide +kernel
  have step : surplus q H = surplus q (111*q+1)+slope*((H:ℤ)-(111*q+1:ℕ)) := by
    unfold surplus slope sourceSize localSize
    push_cast
    ring
  rw [step]
  have h : (0:ℤ)≤(H:ℤ)-(111*q+1:ℕ) := sub_nonneg.mpr (by exact_mod_cast hH)
  exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)

private theorem interpolation_budget {q H WF : ℕ} (hq : q=1 ∨ q=2) (high : 111*q+1≤H)
    (wf : minWF≤WF) (k : I → ℕ) (hk : ∀ i,k i≤3) :
    (∑ i, (localSize (mult m 0 (k i)) s q (H+delay q) -
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
    sourceSize wY W s q (H+delay q) - sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have hm (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,hm]
  have fcap : q*((W-minWF)/(wY-1))≤delay q+1 := by
    exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
  have cf := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have cost := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) =>
    sub_le_sub_left (local_cofactor hq (hk i)) (localSize m s q (H+delay q)))
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
  have bound := scalar hq high
  change 0 < _ - _ - _ at bound
  linarith only [cf,cost,bound]

theorem charge_window (k : I → ℕ) (S : Finset I) :
    (-5*(N:ℤ) ≤ 0-∑ i∈S,charge (k i)) ∧ (0-∑ i∈S,charge (k i) ≤ (N:ℤ)) := by
  have low (i : I) (_ : i∈S) : (-1:ℤ)≤charge (k i) := by unfold charge; omega
  have high (i : I) (_ : i∈S) : charge (k i)≤(5:ℤ) := by unfold charge; omega
  have a := Finset.sum_le_sum low
  have b := Finset.sum_le_sum high
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  have count : S.card≤N := card ▸ Finset.card_le_univ S
  simp only [Finset.sum_const,nsmul_eq_mul] at a b
  omega

private theorem ark_ceiling {q : ℕ} (hq : q=1 ∨ q=2) :
    max (seedCap q:ℚ) (B6410HybridP64.arklibBoundPowQ q B (seedCap q)) ≤
      if q=1 then 3000000000000000000 else 3000000000000000000 := by
  rcases hq with rfl | rfl <;> decide +kernel

attribute [local irreducible] Polynomial.resultant in
private theorem resultant_seed_bound {L : Type} [Field L] [CharP L 2]
    (F G : ContactPoly (Polynomial L)) (d q H U D : ℕ)
    (hf : mixed q F≤H) (hg : mixed q G≤H+D) (hu : H≤U) (j a : ℕ) :
    (((resultant F G 1 d).coeff j).coeff a).natDegree≤(d+1)*U+D := by
  let p := ((resultant F G 1 d).coeff j).coeff a
  change p.natDegree≤_
  by_cases zero : p=0
  · rw [zero,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have ne : p.coeff p.natDegree≠0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr zero
  have hh := B6402RegularSystem.resultant_weight F G q H (H+D) d hf hg a j p.natDegree ne
  simp only [zero_mul,zero_add,one_mul] at hh
  have hb : p.natDegree≤(d+1)*H+D := by
    rw [Nat.add_mul,one_mul]
    clear * - hh
    omega
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)

private theorem ark_below_limit {q : ℕ} (hq : q=1 ∨ q=2) :
    (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000) < 3001000000000000000 := by
  rcases hq with rfl | rfl <;> decide +kernel

attribute [local irreducible] B6407HybridP64.arklibBoundPowQ Polynomial.resultant in
private theorem ark_from_uniform_budget {u₀ u₁ : I → K} {q : ℕ} (qpos : 1≤q)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (μ σ weight delayCap wfCap : ℕ) (hi : f.WF≤wfCap) (hs : 1≤σ)
    (wc : q*(weight/(wY-1))≤delayCap+1) (mc : q*(σ+2*μ)≤delayCap+1)
    (load : (weight:ℤ)<2*(μ:ℤ)*A)
    (budget : let H := mixed q f.F
      (∑ i, (localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
        localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
      sourceSize wY weight σ q (H+delayCap) - sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    let β := (weight+σ*(wfCap-(wY-1)))/wY
    let cap := (σ+1)*(1902+q)+delayCap
    (S.card:ℚ) ≤ max (cap:ℚ) (B6410HybridP64.arklibBoundPowQ q β cap) := by
  classical
  let H := mixed q f.F
  let T := H+delayCap
  have hH : H≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
  have ht : H≤T := Nat.le_add_right _ _
  have tsub : T-H=delayCap := by omega
  have capW : q*(weight/(wY-1))≤T-H+1 := by rwa [tsub]
  have capM i : q*(σ+2*mult μ 0 (f.k i))≤T-H+1 := by
    simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
  have rootLoad : (weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))) := by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
  obtain ⟨G,proper,gW,gT,_,each⟩ := resultant_for_slot (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
    (by decide : 1<wY) hs ht (Nat.zero_le μ)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
    capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
  let R := resultant f.F G 1 σ
  have original := weightedSupportDegree_resultant_le f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
  have within : weightedSupportDegree R wY ≤ weight+σ*(f.WF-(wY-1)) := by
    simpa only [R,Nat.one_mul] using original
  have room := within.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
  have rb : R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY := by
    have rcoeff : R.coeff R.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr proper
    have wr := coeffWeight_le_of_ne R wY R.natDegree rcoeff
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_add_left _ _).trans (wr.trans room)
  have capR j a : ((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap :=
    resultant_seed_bound f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
  have van z (hz : z∈S) : triEval R z (P z)=0 := by
    obtain ⟨low,upper⟩ := charge_window f.k (Az z)
    exact (each z (P z) (Az z) (deg z hz) (many z hz)
      (fun i hi => by simpa only [B6407HybridP64.eval_linePow] using agree z hz i hi)
      (onF z hz) low upper).1
  exact B6410HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos R _ _ proper rb capR
    S P Az deg van many agree bad

/-- A high mixed-height factor has fewer than two quadrillion bad original
labels at the 6410 agreement threshold, uniformly over the fitted gaps. -/
theorem high_factor {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (high : 111*q+1≤mixed q f.F)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card < 3001000000000000000 := by
  have qpos : 1≤q := by clear * - hq; omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := interpolation_budget hq high lo f.k hk
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad


attribute [local irreducible] B6407HybridP64.arklibBoundPowQ Polynomial.resultant in
private theorem ark_from_uniform_budget_raw {u₀ u₁ : I → K} {q : ℕ} (qpos : 1≤q)
    (WF : ℕ) (fc : KerDIdx wY WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (eq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (fw : wdeg wY F=WF)
    (lower : wY-1≤WF) (slope : F.natDegree=1) (invariant : contactDeriv F=0)
    (irreducible : Irreducible F) (lifted : Irreducible (liftCRat F))
    (k : I → ℕ)
    (ord : ∀ i,twOrdGE (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) a b≠0)
    (seed : wYZ q F≤1902)
    (μ σ weight delayCap wfCap : ℕ) (hi : WF≤wfCap) (hs : 1≤σ)
    (wc : q*(weight/(wY-1))≤delayCap+1) (mc : q*(σ+2*μ)≤delayCap+1)
    (load : (weight:ℤ)<2*(μ:ℤ)*A)
    (budget : let H := mixed q F
      (∑ i, (localSize (mult μ 0 (k i)) σ q (H+delayCap) -
        localSize (mult μ 0 (k i)-k i) (σ-1) q (H+delayCap-H))) <
      sourceSize wY weight σ q (H+delayCap) - sourceSize wY (weight-WF) (σ-1) q (H+delayCap-H))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    let β := (weight+σ*(wfCap-(wY-1)))/wY
    let cap := (σ+1)*(1902+q)+delayCap
    (S.card:ℚ) ≤ max (cap:ℚ) (B6410HybridP64.arklibBoundPowQ q β cap) := by
  classical
  let H := mixed q F
  let T := H+delayCap
  have hH : H≤1902+q := (at_most_input q F).trans (by rw [slope,mul_one]; omega)
  have ht : H≤T := Nat.le_add_right _ _
  have tsub : T-H=delayCap := by omega
  have capW : q*(weight/(wY-1))≤T-H+1 := by rwa [tsub]
  have capM i : q*(σ+2*mult μ 0 (k i))≤T-H+1 := by
    simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
  have rootLoad : (weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))) := by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
  obtain ⟨G,proper,gW,gT,_,each⟩ := resultant_for_slot (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
    (by decide : 1<wY) hs ht (Nat.zero_le μ)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    k fc F eq fw rfl slope invariant irreducible lifted ord exactOrd
    capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
  let R := resultant F G 1 σ
  have original := weightedSupportDegree_resultant_le F G wY WF weight 1 σ fw.le gW (by simpa using lower)
  have within : weightedSupportDegree R wY ≤ weight+σ*(WF-(wY-1)) := by
    simpa only [R,Nat.one_mul] using original
  have room := within.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
  have rb : R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY := by
    have rcoeff : R.coeff R.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr proper
    have wr := coeffWeight_le_of_ne R wY R.natDegree rcoeff
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_add_left _ _).trans (wr.trans room)
  have capR j a : ((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap :=
    resultant_seed_bound F G σ q H (1902+q) delayCap le_rfl gT hH j a
  have van z (hz : z∈S) : triEval R z (P z)=0 := by
    obtain ⟨low,upper⟩ := charge_window k (Az z)
    exact (each z (P z) (Az z) (deg z hz) (many z hz)
      (fun i hi => by simpa only [B6407HybridP64.eval_linePow] using agree z hz i hi)
      (onF z hz) low upper).1
  exact B6410HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos R _ _ proper rb capR
    S P Az deg van many agree bad

theorem high_factor_raw {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (WF : ℕ) (fc : KerDIdx wY WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (eq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (fw : wdeg wY F=WF)
    (slope : F.natDegree=1) (invariant : contactDeriv F=0)
    (irreducible : Irreducible F) (lifted : Irreducible (liftCRat F))
    (degree : ∀ j,(F.coeff j).natDegree≤5)
    (k : I → ℕ)
    (ord : ∀ i,twOrdGE (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) (k i))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) a b≠0)
    (seed : wYZ q F≤1902) (lo : 5242874≤WF) (hi : WF≤5872020) (high : 111*q+1≤mixed q F)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card < 3001000000000000000 := by
  have qpos : 1≤q := by clear * - hq; omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ fc F eq irreducible slope degree (ord i)
  have budget := interpolation_budget hq high lo k hk
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  have lower : wY-1≤WF := (by decide : wY-1≤5242874).trans lo
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget_raw qpos WF fc F eq fw lower slope invariant irreducible lifted
    k ord exactOrd seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad


private def sparseSurplus (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)-
    ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
    53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem sparse_scalar {q H : ℕ} (hq : q=1 ∨ q=2) (high : 42*q≤H) :
    0<sparseSurplus q H := by
  have start : 0<sparseSurplus q (42*q) := by
    rcases hq with rfl|rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have nonnegative : 0≤slope := by decide +kernel
  have changeH : sparseSurplus q H=sparseSurplus q (42*q)+slope*((H:ℤ)-(42*q:ℕ)) := by
    unfold sparseSurplus slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))

private theorem local_cofactor_le2 {q j : ℕ} (hq : q=1 ∨ q=2) (hj : j≤2) :
    localSize (m-2) (s-1) q (delay q) ≤ localSize (m-j) (s-1) q (delay q) := by
  rcases hq with rfl|rfl <;> interval_cases j <;> decide +kernel

private theorem sparse_interpolation_budget {q H WF : ℕ} (hq : q=1 ∨ q=2)
    (high : 42*q≤H) (wf : minWF≤WF) (k : I→ℕ) (hk : ∀ i,k i≤3)
    (count : (Finset.univ.filter fun i => k i=3).card≤53964) :
    (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
      sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have mi (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,mi]
  let a := localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
  let b := localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
  have bp : 0≤b := sub_nonneg.mpr (local_cofactor hq (by decide : 2≤3))
  have site (i : I) :
      localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤a+(if k i=3 then b else 0) := by
    have cap := hk i
    by_cases k3 : k i=3
    · simp only [k3, ↓reduceIte]
      dsimp only [a, b]
      ring_nf; exact le_rfl
    · simp only [k3, ↓reduceIte, add_zero]
      apply sub_le_sub_left
      exact local_cofactor_le2 hq (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => site i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at total
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
  have count' : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤53964 := by exact_mod_cast count
  have hmul : ((Finset.univ.filter fun i => k i=3).card:ℤ)*b ≤ 53964*b :=
    mul_le_mul_of_nonneg_right count' bp
  have bound : (∑ i : I, (localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
      (N:ℤ)*a + 53964*b :=
    le_trans total (Int.add_le_add_left hmul ((N:ℤ)*a))
  have fcap : q*((W-minWF)/(wY-1))≤delay q+1 :=
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
  have cofactor := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have surplus := sparse_scalar hq high
  change 0 < sourceSize wY W s q (H+delay q) - sourceSize wY (W-minWF) (s-1) q (delay q) -
    ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) -
    53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) at surplus
  dsimp only [a, b] at bound
  have hlin : (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)) =
      ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) := by ring
  rw [hlin] at bound
  have h1 := sub_le_sub_left cofactor (sourceSize wY W s q (H+delay q))
  have h2 : ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) <
      sourceSize wY W s q (H+delay q) - sourceSize wY (W-minWF) (s-1) q (delay q) := by
    exact sub_pos.mp (by rw [← sub_sub]; exact surplus)
  exact lt_of_le_of_lt bound (lt_of_lt_of_le h2 h1)

/-- Sharper height cut after the grouped alphabet bound caps order-three sites. -/
theorem high_factor_of_order_three_cap {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (high : 42*q≤mixed q f.F)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤53964)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card<3001000000000000000 := by
  have qpos : 1≤q := by omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := sparse_interpolation_budget hq high lo f.k hk ncap
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad

private def sparseSurplus_far37 (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-(5288874 : ℕ)) (s-1) q (delay q)-
    ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
    53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem sparse_scalar_far37 {q H : ℕ} (hq : q=1 ∨ q=2) (high : 41*q≤H) :
    0<sparseSurplus_far37 q H := by
  have start : 0<sparseSurplus_far37 q (41*q) := by
    rcases hq with rfl|rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have nonnegative : 0≤slope := by decide +kernel
  have changeH : sparseSurplus_far37 q H=sparseSurplus_far37 q (41*q)+slope*((H:ℤ)-(41*q:ℕ)) := by
    unfold sparseSurplus_far37 slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))

private theorem local_cofactor_le2_far37 {q j : ℕ} (hq : q=1 ∨ q=2) (hj : j≤2) :
    localSize (m-2) (s-1) q (delay q) ≤ localSize (m-j) (s-1) q (delay q) := by
  rcases hq with rfl|rfl <;> interval_cases j <;> decide +kernel

private theorem sparse_interpolation_budget_far37 {q H WF : ℕ} (hq : q=1 ∨ q=2)
    (high : 41*q≤H) (wf : (5288874 : ℕ)≤WF) (k : I→ℕ) (hk : ∀ i,k i≤3)
    (count : (Finset.univ.filter fun i => k i=3).card≤53964) :
    (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
      sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have mi (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,mi]
  let a := localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
  let b := localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
  have bp : 0≤b := sub_nonneg.mpr (local_cofactor hq (by decide : 2≤3))
  have site (i : I) :
      localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤a+(if k i=3 then b else 0) := by
    have cap := hk i
    by_cases k3 : k i=3
    · simp only [k3, ↓reduceIte]
      dsimp only [a, b]
      ring_nf; exact le_rfl
    · simp only [k3, ↓reduceIte, add_zero]
      apply sub_le_sub_left
      exact local_cofactor_le2_far37 hq (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => site i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at total
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
  have count' : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤53964 := by exact_mod_cast count
  have hmul : ((Finset.univ.filter fun i => k i=3).card:ℤ)*b ≤ 53964*b :=
    mul_le_mul_of_nonneg_right count' bp
  have bound : (∑ i : I, (localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
      (N:ℤ)*a + 53964*b :=
    le_trans total (Int.add_le_add_left hmul ((N:ℤ)*a))
  have fcap : q*((W-(5288874 : ℕ))/(wY-1))≤delay q+1 :=
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W (5288874 : ℕ)))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
  have cofactor := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-(5288874 : ℕ)) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have surplus := sparse_scalar_far37 hq high
  change 0 < sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5288874 : ℕ)) (s-1) q (delay q) -
    ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) -
    53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) at surplus
  dsimp only [a, b] at bound
  have hlin : (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)) =
      ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) := by ring
  rw [hlin] at bound
  have h1 := sub_le_sub_left cofactor (sourceSize wY W s q (H+delay q))
  have h2 : ((N:ℤ)-53964)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      53964*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) <
      sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5288874 : ℕ)) (s-1) q (delay q) := by
    exact sub_pos.mp (by rw [← sub_sub]; exact surplus)
  exact lt_of_le_of_lt bound (lt_of_lt_of_le h2 h1)

/-- Sharper height cut after the grouped alphabet bound caps order-three sites. -/
theorem high_factor_of_order_three_cap_far37 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5288874≤f.WF) (hi : f.WF≤5872020) (high : 41*q≤mixed q f.F)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤53964)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card<3001000000000000000 := by
  have qpos : 1≤q := by omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := sparse_interpolation_budget_far37 hq high lo f.k hk ncap
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad

private def sparseSurplus_middle41 (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-(5274874 : ℕ)) (s-1) q (delay q)-
    ((N:ℤ)-46000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
    46000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem sparse_scalar_middle41 {q H : ℕ} (hq : q=1 ∨ q=2) (high : 41*q≤H) :
    0<sparseSurplus_middle41 q H := by
  have start : 0<sparseSurplus_middle41 q (41*q) := by
    rcases hq with rfl|rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have nonnegative : 0≤slope := by decide +kernel
  have changeH : sparseSurplus_middle41 q H=sparseSurplus_middle41 q (41*q)+slope*((H:ℤ)-(41*q:ℕ)) := by
    unfold sparseSurplus_middle41 slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))

private theorem local_cofactor_le2_middle41 {q j : ℕ} (hq : q=1 ∨ q=2) (hj : j≤2) :
    localSize (m-2) (s-1) q (delay q) ≤ localSize (m-j) (s-1) q (delay q) := by
  rcases hq with rfl|rfl <;> interval_cases j <;> decide +kernel

private theorem sparse_interpolation_budget_middle41 {q H WF : ℕ} (hq : q=1 ∨ q=2)
    (high : 41*q≤H) (wf : (5274874 : ℕ)≤WF) (k : I→ℕ) (hk : ∀ i,k i≤3)
    (count : (Finset.univ.filter fun i => k i=3).card≤46000) :
    (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
      sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have mi (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,mi]
  let a := localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
  let b := localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
  have bp : 0≤b := sub_nonneg.mpr (local_cofactor hq (by decide : 2≤3))
  have site (i : I) :
      localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤a+(if k i=3 then b else 0) := by
    have cap := hk i
    by_cases k3 : k i=3
    · simp only [k3, ↓reduceIte]
      dsimp only [a, b]
      ring_nf; exact le_rfl
    · simp only [k3, ↓reduceIte, add_zero]
      apply sub_le_sub_left
      exact local_cofactor_le2_middle41 hq (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => site i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at total
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
  have count' : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤46000 := by exact_mod_cast count
  have hmul : ((Finset.univ.filter fun i => k i=3).card:ℤ)*b ≤ 46000*b :=
    mul_le_mul_of_nonneg_right count' bp
  have bound : (∑ i : I, (localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
      (N:ℤ)*a + 46000*b :=
    le_trans total (Int.add_le_add_left hmul ((N:ℤ)*a))
  have fcap : q*((W-(5274874 : ℕ))/(wY-1))≤delay q+1 :=
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W (5274874 : ℕ)))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
  have cofactor := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-(5274874 : ℕ)) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have surplus := sparse_scalar_middle41 hq high
  change 0 < sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5274874 : ℕ)) (s-1) q (delay q) -
    ((N:ℤ)-46000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) -
    46000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) at surplus
  dsimp only [a, b] at bound
  have hlin : (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      46000*(localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)) =
      ((N:ℤ)-46000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      46000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) := by ring
  rw [hlin] at bound
  have h1 := sub_le_sub_left cofactor (sourceSize wY W s q (H+delay q))
  have h2 : ((N:ℤ)-46000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      46000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) <
      sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5274874 : ℕ)) (s-1) q (delay q) := by
    exact sub_pos.mp (by rw [← sub_sub]; exact surplus)
  exact lt_of_le_of_lt bound (lt_of_lt_of_le h2 h1)

/-- Sharper height cut after the grouped alphabet bound caps order-three sites. -/
theorem high_factor_of_order_three_cap_middle41 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5274874≤f.WF) (hi : f.WF≤5872020) (high : 41*q≤mixed q f.F)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤46000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card<3001000000000000000 := by
  have qpos : 1≤q := by omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := sparse_interpolation_budget_middle41 hq high lo f.k hk ncap
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad

private def sparseSurplus_lower42 (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-(5250874 : ℕ)) (s-1) q (delay q)-
    ((N:ℤ)-32000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
    32000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem sparse_scalar_lower42 {q H : ℕ} (hq : q=1 ∨ q=2) (high : 41*q≤H) :
    0<sparseSurplus_lower42 q H := by
  have start : 0<sparseSurplus_lower42 q (41*q) := by
    rcases hq with rfl|rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have nonnegative : 0≤slope := by decide +kernel
  have changeH : sparseSurplus_lower42 q H=sparseSurplus_lower42 q (41*q)+slope*((H:ℤ)-(41*q:ℕ)) := by
    unfold sparseSurplus_lower42 slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))

private theorem local_cofactor_le2_lower42 {q j : ℕ} (hq : q=1 ∨ q=2) (hj : j≤2) :
    localSize (m-2) (s-1) q (delay q) ≤ localSize (m-j) (s-1) q (delay q) := by
  rcases hq with rfl|rfl <;> interval_cases j <;> decide +kernel

private theorem sparse_interpolation_budget_lower42 {q H WF : ℕ} (hq : q=1 ∨ q=2)
    (high : 41*q≤H) (wf : (5250874 : ℕ)≤WF) (k : I→ℕ) (hk : ∀ i,k i≤3)
    (count : (Finset.univ.filter fun i => k i=3).card≤32000) :
    (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
      sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have mi (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,mi]
  let a := localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
  let b := localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
  have bp : 0≤b := sub_nonneg.mpr (local_cofactor hq (by decide : 2≤3))
  have site (i : I) :
      localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤a+(if k i=3 then b else 0) := by
    have cap := hk i
    by_cases k3 : k i=3
    · simp only [k3, ↓reduceIte]
      dsimp only [a, b]
      ring_nf; exact le_rfl
    · simp only [k3, ↓reduceIte, add_zero]
      apply sub_le_sub_left
      exact local_cofactor_le2_lower42 hq (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => site i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at total
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
  have count' : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤32000 := by exact_mod_cast count
  have hmul : ((Finset.univ.filter fun i => k i=3).card:ℤ)*b ≤ 32000*b :=
    mul_le_mul_of_nonneg_right count' bp
  have bound : (∑ i : I, (localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
      (N:ℤ)*a + 32000*b :=
    le_trans total (Int.add_le_add_left hmul ((N:ℤ)*a))
  have fcap : q*((W-(5250874 : ℕ))/(wY-1))≤delay q+1 :=
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W (5250874 : ℕ)))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
  have cofactor := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-(5250874 : ℕ)) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have surplus := sparse_scalar_lower42 hq high
  change 0 < sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5250874 : ℕ)) (s-1) q (delay q) -
    ((N:ℤ)-32000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) -
    32000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) at surplus
  dsimp only [a, b] at bound
  have hlin : (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      32000*(localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)) =
      ((N:ℤ)-32000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      32000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) := by ring
  rw [hlin] at bound
  have h1 := sub_le_sub_left cofactor (sourceSize wY W s q (H+delay q))
  have h2 : ((N:ℤ)-32000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      32000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) <
      sourceSize wY W s q (H+delay q) - sourceSize wY (W-(5250874 : ℕ)) (s-1) q (delay q) := by
    exact sub_pos.mp (by rw [← sub_sub]; exact surplus)
  exact lt_of_le_of_lt bound (lt_of_lt_of_le h2 h1)

/-- Sharper height cut after the grouped alphabet bound caps order-three sites. -/
theorem high_factor_of_order_three_cap_lower42 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5250874≤f.WF) (hi : f.WF≤5872020) (high : 41*q≤mixed q f.F)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤32000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card<3001000000000000000 := by
  have qpos : 1≤q := by omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := sparse_interpolation_budget_lower42 hq high lo f.k hk ncap
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad

private def sparseSurplus_near37 (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)-
    ((N:ℤ)-8000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
    8000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))

private theorem sparse_scalar_near37 {q H : ℕ} (hq : q=1 ∨ q=2) (high : 41*q≤H) :
    0<sparseSurplus_near37 q H := by
  have start : 0<sparseSurplus_near37 q (41*q) := by
    rcases hq with rfl|rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
  have nonnegative : 0≤slope := by decide +kernel
  have changeH : sparseSurplus_near37 q H=sparseSurplus_near37 q (41*q)+slope*((H:ℤ)-(41*q:ℕ)) := by
    unfold sparseSurplus_near37 slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))

private theorem local_cofactor_le2_near37 {q j : ℕ} (hq : q=1 ∨ q=2) (hj : j≤2) :
    localSize (m-2) (s-1) q (delay q) ≤ localSize (m-j) (s-1) q (delay q) := by
  rcases hq with rfl|rfl <;> interval_cases j <;> decide +kernel

private theorem sparse_interpolation_budget_near37 {q H WF : ℕ} (hq : q=1 ∨ q=2)
    (high : 41*q≤H) (wf : minWF≤WF) (k : I→ℕ) (hk : ∀ i,k i≤3)
    (count : (Finset.univ.filter fun i => k i=3).card≤8000) :
    (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
      localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
      sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H) := by
  have ht : H+delay q-H=delay q := by omega
  have mi (i : I) : mult m 0 (k i)=m := by simp [mult]
  simp only [ht,mi]
  let a := localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
  let b := localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
  have bp : 0≤b := sub_nonneg.mpr (local_cofactor hq (by decide : 2≤3))
  have site (i : I) :
      localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤a+(if k i=3 then b else 0) := by
    have cap := hk i
    by_cases k3 : k i=3
    · simp only [k3, ↓reduceIte]
      dsimp only [a, b]
      ring_nf; exact le_rfl
    · simp only [k3, ↓reduceIte, add_zero]
      apply sub_le_sub_left
      exact local_cofactor_le2_near37 hq (by omega)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => site i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at total
  have card : Fintype.card I=N := by rw [BinaryIRSProfile.card_index]; rfl
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
  have count' : ((Finset.univ.filter fun i => k i=3).card:ℤ)≤8000 := by exact_mod_cast count
  have hmul : ((Finset.univ.filter fun i => k i=3).card:ℤ)*b ≤ 8000*b :=
    mul_le_mul_of_nonneg_right count' bp
  have bound : (∑ i : I, (localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
      (N:ℤ)*a + 8000*b :=
    le_trans total (Int.add_le_add_left hmul ((N:ℤ)*a))
  have fcap : q*((W-minWF)/(wY-1))≤delay q+1 :=
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
      (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
  have cofactor := source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
    (by decide) (Nat.sub_le_sub_left wf W) fcap
  have surplus := sparse_scalar_near37 hq high
  change 0 < sourceSize wY W s q (H+delay q) - sourceSize wY (W-minWF) (s-1) q (delay q) -
    ((N:ℤ)-8000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) -
    8000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) at surplus
  dsimp only [a, b] at bound
  have hlin : (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      8000*(localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)) =
      ((N:ℤ)-8000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      8000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) := by ring
  rw [hlin] at bound
  have h1 := sub_le_sub_left cofactor (sourceSize wY W s q (H+delay q))
  have h2 : ((N:ℤ)-8000)*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)) +
      8000*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q)) <
      sourceSize wY W s q (H+delay q) - sourceSize wY (W-minWF) (s-1) q (delay q) := by
    exact sub_pos.mp (by rw [← sub_sub]; exact surplus)
  exact lt_of_le_of_lt bound (lt_of_lt_of_le h2 h1)

/-- Sharper height cut after the grouped alphabet bound caps order-three sites. -/
theorem high_factor_of_order_three_cap_near37 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (high : 41*q≤mixed q f.F)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤8000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card<3001000000000000000 := by
  have qpos : 1≤q := by omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have budget := sparse_interpolation_budget_near37 hq high lo f.k hk ncap
  have wc : q*(W/(wY-1))≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
  have mc : q*(s+2*m)≤delay q+1 :=
    (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
  apply (Nat.cast_lt (α:=ℚ)).mp
  refine lt_of_le_of_lt ?_ (ark_below_limit hq)
  refine le_trans ?_ (ark_ceiling hq)
  exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
    (by decide +kernel) budget S P Az deg many agree onF bad

end ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6410
