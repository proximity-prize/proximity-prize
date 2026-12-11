import ProximityPrize.SubmissionBinaryLower.ExteriorZeroModel6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly B6407GradedShear B6407IntFarkas
open B6407HybridP64 (linePow eval_linePow)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem cleaned_weight_zm_aux_exterior6411 (W base s b reg n3 WF Wcap : ℕ)
    (hpos : 1≤2*(base*1481948)) (hwf : WF≤5540540) (hn3 : n3≤14806)
    (raw : W+2*b*reg≤2*(base*1481948+b*reg+b*n3)-1+s*(WF-1048574))
    (hcap : 2*(base*1481948+b*14806)-1+s*(5540540-1048574)≤Wcap) : W≤Wcap := by
  have h1 : b*n3≤b*14806 := Nat.mul_le_mul_left b hn3
  have h2 : s*(WF-1048574)≤s*(5540540-1048574) := Nat.mul_le_mul_left s (Nat.sub_le_sub_right hwf _)
  have hpos' : 1 ≤ 2*(base*1481948+b*n3) := hpos.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  have h3 : 2*(base*1481948+b*reg+b*n3)-1 = 2*(base*1481948+b*n3)-1 + 2*b*reg := by
    have eq : 2*(base*1481948+b*reg+b*n3) = 2*(base*1481948+b*n3) + 2*b*reg := by ring
    rw [eq, Nat.sub_add_comm hpos']
  have h4 : W + 2*b*reg ≤ (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by
    rw [h3] at raw
    calc W + 2*b*reg ≤ 2*(base*1481948+b*n3)-1 + 2*b*reg + s*(WF-1048574) := raw
      _ = (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by ring
  have h5 : W ≤ 2*(base*1481948+b*n3)-1 + s*(WF-1048574) := Nat.le_of_add_le_add_right h4
  have h6 : 2*(base*1481948+b*n3)-1 ≤ 2*(base*1481948+b*14806)-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left h1 _)) 1
  exact h5.trans ((Nat.add_le_add h6 h2).trans hcap)

private theorem base_pos_mul_exterior6411 (b : ℕ) (hb : 1 ≤ b) : 1 ≤ 2 * (b * 1481948) := by omega
private theorem six_le_bound_exterior6411 (a b c : ℕ) (h : a + 2 * b + 6 * c ≤ 88841) : c ≤ 14806 := by omega

theorem cleaned_weight_zm_exterior6411 {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hv : p.v=0) (hbase : 1≤p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) {W WF Wcap : ℕ}
    (wf : WF≤5540540) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤88841)
    (raw : W+2*p.b*(regular f).card≤spatialCap p f+p.s*(WF-1048574))
    (hcap : 2*(p.base*1481948+p.b*14806)-1+p.s*(5540540-1048574)≤Wcap) :
    W≤Wcap := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hboost,hu,hv,add_zero,zero_mul,zero_mul,add_zero,add_zero] at raw
  exact cleaned_weight_zm_aux_exterior6411 W p.base p.s p.b (regular f).card (three f).card WF Wcap
    (base_pos_mul_exterior6411 p.base hbase) wf (six_le_bound_exterior6411 _ _ _ alphabet) raw hcap


private abbrev extWeight13 : ℕ := 44419183199
private def extWitness13 (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,244,9290246292,306,491,432882,2968949281,9290415737,0,0⟩ else ⟨true,244,9290246292,306,491,432882,2968949281,18580831474,0,0⟩
private theorem extCheck13 (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 8300 (plan13.J+4*plan13.s) extWeight13 priceGap13 q (priceSeed13 q)
      (priceBudget13 q) (extWitness13 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
private theorem extRoom13 (q : ℕ) : 2097152*(40*q)+10000000000000000*q+priceBudget13 q≤
    5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget13]
  omega
theorem plan13_exterior_payment6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5540540)
    (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤88841)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤11500)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (bad : Finset K) (badCard : bad.card≤10000000000000000*q)
    (units : ∀ z∈S,z∉bad → IsCoprime rho (((evalZContact f.F z).coeff 1).eval (P z)))
    (jetFactor : NativeExteriorFactor6411 plan13 f d rho) (test : NativeExteriorSurplus6411 plan13 f d rho) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have ht : mixed q f.F≤40*q := window.height.le
  have hH : mixed q f.F≤q*plan13.seed :=
    ht.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan13.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩ := model_exterior_capture_r06411 plan13 rfl f mid d red
    (by decide) hH (by decide) wf rho pn away jetFactor test
  let E := Eold ∪ bad
  have loss : E.card≤2097152*(40*q)+10000000000000000*q :=
    (Finset.card_union_le Eold bad).trans (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 ht)) badCard)
  have qw : weightedSupportDegree Q wY≤extWeight13 :=
    cleaned_weight_zm_exterior6411 plan13 rfl rfl rfl rfl (by decide) f cap hi alphabet wt (by decide)
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed13 q := by
    have h1 := seed j a
    have h2 : q*plan13.seed+plan13.s*(mixed q f.F)≤priceSeed13 q := by
      simp only [plan13,priceSeed13]
      omega
    exact h1.trans h2
  have root (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←b.message,←b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow,←b.fitSet,b.fullFits,b.message,b.received]
    exact capture z (fun h => he (Finset.mem_union_left _ h)) (P z) (Az z) pd eq fit
      (units z hz (fun h => he (Finset.mem_union_right _ h))) (native_load plan13 (by decide) b)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(8300:ℤ)*((Az z).card-1481948)≤priceGap13 := by
    obtain ⟨b⟩ := native z hz
    exact cleaned_deficit_zm plan13 rfl rfl rfl rfl (by decide) f cap _ f.WF _ 11500 _ _ _
      wt wf (gap z hz) (B6407BetaMarked.charge_identity b cap)
      (order_sum_zm plan13 rfl rfl b cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord)
  have tk : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget13 q) :=
    SliceTicket.lineOrder Q 8300 (plan13.J+4*plan13.s) (priceSeed13 q) extWeight13 priceGap13
      (extWitness13 q) (extCheck13 q hq) qn qd zc qw
      (fun z hz => root z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget13 q,fun _ => Finset.sdiff_subset,?_,fun _ => tk,?_⟩
  · intro z hz
    by_cases en : z∈E
    · exact Finset.mem_union_left _ en
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,en⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right loss _).trans (extRoom13 q)


private abbrev extWeight16 : ℕ := 31093428239
private def extWitness16 (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,309,7959916577,250,389,432984,3781414341,7960035189,0,0⟩ else ⟨true,309,7959916577,250,389,432984,3781414341,15920070378,0,0⟩
private theorem extCheck16 (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 5810 (plan16.J+4*plan16.s) extWeight16 priceGap16 q (priceSeed16 q)
      (priceBudget16 q) (extWitness16 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
private theorem extRoom16 (q : ℕ) : 2097152*(40*q)+10000000000000000*q+priceBudget16 q≤
    5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget16]
  omega
theorem plan16_exterior_payment6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5540540)
    (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤88841)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (bad : Finset K) (badCard : bad.card≤10000000000000000*q)
    (units : ∀ z∈S,z∉bad → IsCoprime rho (((evalZContact f.F z).coeff 1).eval (P z)))
    (jetFactor : NativeExteriorFactor6411 plan16 f d rho) (test : NativeExteriorSurplus6411 plan16 f d rho) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  have ht : mixed q f.F≤40*q := window.height.le
  have hH : mixed q f.F≤q*plan16.seed :=
    ht.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan16.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩ := model_exterior_capture_r06411 plan16 rfl f mid d red
    (by decide) hH (by decide) wf rho pn away jetFactor test
  let E := Eold ∪ bad
  have loss : E.card≤2097152*(40*q)+10000000000000000*q :=
    (Finset.card_union_le Eold bad).trans (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 ht)) badCard)
  have qw : weightedSupportDegree Q wY≤extWeight16 :=
    cleaned_weight_zm_exterior6411 plan16 rfl rfl rfl rfl (by decide) f cap hi alphabet wt (by decide)
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed16 q := by
    have h1 := seed j a
    have h2 : q*plan16.seed+plan16.s*(mixed q f.F)≤priceSeed16 q := by
      simp only [plan16,priceSeed16]
      omega
    exact h1.trans h2
  have root (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree≤wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←b.message,←b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow,←b.fitSet,b.fullFits,b.message,b.received]
    exact capture z (fun h => he (Finset.mem_union_left _ h)) (P z) (Az z) pd eq fit
      (units z hz (fun h => he (Finset.mem_union_right _ h))) (native_load plan16 (by decide) b)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(5810:ℤ)*((Az z).card-1481948)≤priceGap16 := by
    obtain ⟨b⟩ := native z hz
    have hg : G_val f.WF f.k (Az z)≤(20971:ℤ) := by have := gap z hz; omega
    exact cleaned_deficit_zm plan16 rfl rfl rfl rfl (by decide) f cap _ f.WF _ 20971 _ _ _
      wt wf hg (B6407BetaMarked.charge_identity b cap)
      (order_sum_zm plan16 rfl rfl b cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord)
  have tk : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget16 q) :=
    SliceTicket.lineOrder Q 5810 (plan16.J+4*plan16.s) (priceSeed16 q) extWeight16 priceGap16
      (extWitness16 q) (extCheck16 q hq) qn qd zc qw
      (fun z hz => root z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget16 q,fun _ => Finset.sdiff_subset,?_,fun _ => tk,?_⟩
  · intro z hz
    by_cases en : z∈E
    · exact Finset.mem_union_left _ en
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,en⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right loss _).trans (extRoom16 q)


#print axioms plan13_exterior_payment6411
#print axioms plan16_exterior_payment6411
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
