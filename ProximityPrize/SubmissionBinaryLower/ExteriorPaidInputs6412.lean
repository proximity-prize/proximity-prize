import ProximityPrize.SubmissionBinaryLower.ExteriorNativeRank6412
import ProximityPrize.SubmissionBinaryLower.ExteriorPrice6412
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

private theorem load {J : Type} [Fintype J] [DecidableEq J] (A B : Finset J)
    (subset : B⊆A) (fit : 1481386≤A.card) (base boost : ℕ) (pos : 0<base) (miss : J→ℕ) :
    2*(base*1481386+(∑ i,miss i)+boost*B.card)-1 <
      ∑ i,if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i := by
  have h (i : J) :
      (if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i) =
      ((if i∈A then 2*base else 0)+2*miss i+(if i∈B then 2*boost else 0)) := by
    by_cases fit : i∈A
    · simp only [ite_eq_left fit]
      split_ifs <;> ring
    · have n : i∉B := fun x => fit (subset x)
      simp [fit,n]
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.mul_sum,nsmul_eq_mul,Nat.cast_id]
  calc
    _ < 2*(base*1481386+(∑ i,miss i)+boost*B.card) := by
      apply Nat.sub_lt _ (by decide)
      positivity
    _ ≤ 2*(base*A.card+(∑ i,miss i)+boost*B.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) _) _)
    _ = _ := by
      simp only [←Finset.mul_sum]
      ring

theorem native_load6412 {u₀ u₁ : I→K} {q : ℕ} (p : Plan) {f : Model u₀ u₁ q} (pos : 0<p.base)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : 1481386≤Az.card) :
    spatialCap12 p f <∑ i,if i∈Az then 2*primary p f i else 2*missed p f i := by
  have agree (i : I) : i∈three f ↔ f.k i=3 := by simp [three]
  have root := load Az (three f) (B6407BetaMarked.all_three_fits d)
    agreement p.base (p.b+p.boost) pos (missed p f)
  unfold spatialCap12 primary
  simpa only [agree] using root

private theorem cleaned_weight_zm_aux_exterior6411 (W base s b v reg e2 n3 WF Wcap : ℕ)
    (hpos : 1≤2*(base*1481386)) (hwf : WF≤5560000) (hlin : v*e2+b*n3≤41251100)
    (raw : W+2*b*reg≤2*(base*1481386+b*reg+v*e2+b*n3)-1+s*(WF-1048574))
    (hcap : 2*(base*1481386+41251100)-1+s*(5560000-1048574)≤Wcap) : W≤Wcap := by
  have h2 : s*(WF-1048574)≤ s*(5560000-1048574) := Nat.mul_le_mul_left s (Nat.sub_le_sub_right hwf _)
  have hpos' : 1 ≤ 2*(base*1481386+(v*e2+b*n3)) := hpos.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  have h3 : 2*(base*1481386+b*reg+v*e2+b*n3)-1 = 2*(base*1481386+(v*e2+b*n3))-1 + 2*b*reg := by
    have eq : 2*(base*1481386+b*reg+v*e2+b*n3) = 2*(base*1481386+(v*e2+b*n3)) + 2*b*reg := by ring
    rw [eq, Nat.sub_add_comm hpos']
  have h4 : W + 2*b*reg ≤ (2*(base*1481386+(v*e2+b*n3))-1 + s*(WF-1048574)) + 2*b*reg := by
    rw [h3] at raw
    calc W + 2*b*reg ≤ 2*(base*1481386+(v*e2+b*n3))-1 + 2*b*reg + s*(WF-1048574) := raw
      _ = (2*(base*1481386+(v*e2+b*n3))-1 + s*(WF-1048574)) + 2*b*reg := by ring
  have h5 : W ≤ 2*(base*1481386+(v*e2+b*n3))-1 + s*(WF-1048574) := Nat.le_of_add_le_add_right h4
  have h6 : 2*(base*1481386+(v*e2+b*n3))-1 ≤ 2*(base*1481386+41251100)-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hlin _)) 1
  exact h5.trans ((Nat.add_le_add h6 h2).trans hcap)

private theorem base_pos_mul_exterior6411 (b : ℕ) (hb : 1 ≤ b) : 1 ≤ 2 * (b * 1481386) := by omega

theorem cleaned_weight_zm_exterior6412 {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hbase : 1≤p.base)
    (hb : p.b=1260) (hv : p.v=550)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) {W WF Wcap : ℕ}
    (wf : WF≤5560000) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤150004)
    (raw : W+2*p.b*(regular f).card≤ spatialCap12 p f+p.s*(WF-1048574))
    (hcap : 2*(p.base*1481386+41251100)-1+p.s*(5560000-1048574)≤Wcap) :
    W≤Wcap := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap12 at raw
  rw [ms,hboost,hu,add_zero,zero_mul,add_zero] at raw
  have hlin : p.v*(ex2 f).card + p.b*(three f).card ≤ 41251100 := by rw [hb, hv]; omega
  have raw' : W+2*p.b*(regular f).card≤2*(p.base*1481386+p.b*(regular f).card+p.v*(ex2 f).card+p.b*(three f).card)-1+p.s*(WF-1048574) := by
    have heq : p.base*1481386+(p.b*(regular f).card+p.v*(ex2 f).card)+p.b*(three f).card =
        p.base*1481386+p.b*(regular f).card+p.v*(ex2 f).card+p.b*(three f).card := by ring
    simpa only [heq] using raw
  exact cleaned_weight_zm_aux_exterior6411 W p.base p.s p.b p.v (regular f).card (ex2 f).card (three f).card WF Wcap
    (base_pos_mul_exterior6411 p.base hbase) wf hlin raw' hcap

private theorem cleaned_deficit_zm_aux (W base s b v reg e2 n3 WF fits Gmax E2max : ℕ) (lineSum G charge : ℤ)
    (hpos : 1≤2*(base*1481386)) (hwf : 1048574≤WF) (he2 : e2≤E2max)
    (raw : W+2*b*reg≤2*(base*1481386+b*reg+v*e2+b*n3)-1+s*(WF-1048574))
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge≤lineSum) :
    (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481386)≤(s*Gmax+2*v*E2max:ℕ) := by
  have sp : 1≤2*(base*1481386+b*reg+v*e2+b*n3) :=
    hpos.trans (Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have rawZ : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481386+(b:ℤ)*reg+(v:ℤ)*e2+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    zify [sp,hwf] at raw
    exact raw
  have sG : (s:ℤ)*G≤(s:ℤ)*(Gmax:ℤ) := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg s)
  have ve2 : 2*(v:ℤ)*e2≤2*(v:ℤ)*E2max := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he2) (by positivity)
  have sRoot : (s:ℤ)*G=(s:ℤ)*((WF:ℤ)-1048574)-(s:ℤ)*charge := by rw [rootGap]; ring
  have hraw' : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481386)+2*((b:ℤ)*reg)+2*(v:ℤ)*e2+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    calc (W:ℤ)+2*(b:ℤ)*reg ≤ 2*((base:ℤ)*1481386+(b:ℤ)*reg+(v:ℤ)*e2+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := rawZ
    _ = 2*((base:ℤ)*1481386)+2*((b:ℤ)*reg)+2*(v:ℤ)*e2+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by ring
  have hgoal : (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481386) = (W:ℤ)-lineSum+2*((base:ℤ)*fits)-2*((base:ℤ)*1481386) := by ring
  have hord' : 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge≤lineSum := by
    calc 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge = (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge := by ring
    _ ≤ lineSum := order
  have hreg : 2*((b:ℤ)*reg) = 2*(b:ℤ)*reg := by ring
  rw [hgoal]
  push_cast
  linarith only [hraw',sG,ve2,sRoot,hord',hreg]

theorem cleaned_deficit_zm6412 {u₀ u₁ : I→K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hbase : 1≤p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3)
    (W WF fits Gmax E2max : ℕ) (G lineSum charge : ℤ)
    (he2 : (ex2 f).card≤E2max)
    (raw : W+2*p.b*(regular f).card≤ spatialCap12 p f+p.s*(WF-1048574))
    (wf : 1048574≤WF)
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(p.base:ℤ))*fits+2*(p.b:ℤ)*(three f).card+(p.s:ℤ)*charge≤lineSum) :
    (W:ℤ)-lineSum+2*(p.base:ℤ)*(fits-1481386)≤(p.s*Gmax+2*p.v*E2max:ℕ) := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap12 at raw
  rw [ms,hboost,hu,add_zero,zero_mul,add_zero] at raw
  have raw' : W+2*p.b*(regular f).card≤2*(p.base*1481386+p.b*(regular f).card+p.v*(ex2 f).card+p.b*(three f).card)-1+p.s*(WF-1048574) := by
    have heq : p.base*1481386+(p.b*(regular f).card+p.v*(ex2 f).card)+p.b*(three f).card =
        p.base*1481386+p.b*(regular f).card+p.v*(ex2 f).card+p.b*(three f).card := by ring
    simpa only [heq] using raw
  exact cleaned_deficit_zm_aux W p.base p.s p.b p.v (regular f).card (ex2 f).card (three f).card WF fits Gmax E2max
    lineSum G charge (base_pos_mul_exterior6411 p.base hbase) wf he2 raw' gap rootGap order

theorem exterior_paid_inputs6412 {u₀ u₁ : I→K} {q : ℕ} (_hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (mid : (f.F.coeff 1).coeff 2=0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5560000)
    (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤150004)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (agreement : ∀ z∈S,1481386≤(Az z).card)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (bad : Finset K) (badCard : bad.card≤10000000000000000*q)
    (units : ∀ z∈S,z∉bad → IsCoprime rho (((evalZContact f.F z).coeff 1).eval (P z)))
    (jetFactor : NativeExteriorFactor6419 plan6412 f d rho) (test : NativeExteriorSurplus6419 plan6412 f d rho) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤30900 ∧
      E.card≤2097152*(40*q)+10000000000000000*q ∧
      (∀ j a, ((Q.coeff j).coeff a).natDegree≤530128000*q) ∧ weightedSupportDegree Q wY≤32710485479 ∧
      (∀ z∈S, z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
      (∀ z∈S, (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(6140:ℤ)*((Az z).card-1481386)≤149608300) := by
  classical
  have ht : mixed q f.F≤40*q := window.height.le
  have hH : mixed q f.F≤q*plan6412.seed :=
    ht.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan6412.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩ := model_exterior_capture_r06419 plan6412 rfl f mid d red
    (by decide) hH (by decide) wf rho pn away jetFactor test
  let E := Eold ∪ bad
  have loss : E.card≤2097152*(40*q)+10000000000000000*q :=
    (Finset.card_union_le Eold bad).trans (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 ht)) badCard)
  have qw : weightedSupportDegree Q wY≤32710485479 :=
    cleaned_weight_zm_exterior6412 plan6412 rfl rfl rfl (by decide) rfl rfl f cap hi alphabet wt (by decide)
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤(530128000*q) := by
    have h1 := seed j a
    have h2 : q*plan6412.seed+plan6412.s*(mixed q f.F)≤(530128000*q) := by
      change q * 530000000 + 3200 * (mixed q f.F) ≤ 530128000 * q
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
      (units z hz (fun h => he (Finset.mem_union_right _ h))) (native_load6412 plan6412 (by decide) b (agreement z hz))
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(6140:ℤ)*((Az z).card-1481386)≤149608300 := by
    obtain ⟨b⟩ := native z hz
    have hg : G_val f.WF f.k (Az z)≤(20971:ℤ) := by have := gap z hz; omega
    have he2 : (ex2 f).card ≤ 75001 := by
      have h := window.charge
      unfold B6407LabelAlphabet.charge at h
      have eq : ex2 f = B6407LabelAlphabet.exceptions f := by
        unfold ex2 B6407LabelAlphabet.exceptions
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eq]; omega
    exact cleaned_deficit_zm6412 plan6412 rfl rfl rfl (by decide) f cap _ f.WF _ 20971 75001 _ _ _ he2
      wt wf hg (B6407BetaMarked.charge_identity b cap)
      (order_sum_zm plan6412 rfl rfl b cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord)
  exact ⟨Q,E,qn,qd,loss,zc,qw,root,deficit⟩
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
