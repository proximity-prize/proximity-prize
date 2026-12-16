import ProximityPrize.SubmissionLower.Layer89Stock
import ProximityPrize.SubmissionLower.Oct86Base
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open Research6966 Oct86
open Research6966.HelperBankRank (cells)
open KoalaRect (rectEvaluated rectComplete)
open Module
open K1_14 (L)
open K1_14_1 (PoleData CRTLift centerEval evaluated_shape evaluated_mono)
open K1_14_2_2_2_1 (jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open scoped Polynomial
open K1_14_1_4 (doubleMap specialized evalRaw)
open Pade (totalJet)
open PadeRank (Plane box)
private theorem chart_total {K:Type*} [Field K] (a b u d:K) (an:a≠0) {Q:Plane K} (qn:Q≠0) :
    totalJet (PadeChart.chart a b u d Q)=totalJet Q := by
  let T:=PadeChart.chart a b u d
  have inj:Function.Injective T:=(PadeChart.chart_equiv a b u d an).1
  have after:T Q≠0:=(map_ne_zero_iff _ inj).mpr qn
  let j:=Q.natDegree+(T Q).natDegree+1
  have source:Q.natDegree<j:=by dsimp only [j];omega
  have target:(T Q).natDegree<j:=by dsimp only [j];omega
  have rel (c:ℕ):totalJet Q<c ↔ totalJet (T Q)<c := by
    let V:=box K c j
    let r:↥V→ₗ[K]V:=T.toLinearMap.restrict (fun _ q=>PadeChart.chart_box a b u d _ _ q)
    have ri:Function.Injective r:=fun _ _ eq=>Subtype.ext (inj (congrArg Subtype.val eq))
    have onto:Function.Surjective r:=LinearMap.surjective_of_injective (K:=K) (V:=↥V) (f:=r) ri
    constructor
    · intro low
      exact ((PadeRank.mem_box after).mp (PadeChart.chart_box a b u d _ _ ((PadeRank.mem_box qn).mpr ⟨low,source⟩))).1
    · intro low
      obtain ⟨R,eq⟩:=onto ⟨T Q,(PadeRank.mem_box after).mpr ⟨low,target⟩⟩
      have id:R.val=Q:=inj (congrArg Subtype.val eq)
      exact ((PadeRank.mem_box qn).mp (id ▸ R.property)).1
  exact le_antisymm (Nat.le_of_lt_succ ((rel _).mp (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((rel _).mpr (Nat.lt_succ_self _)))

theorem evaluated_weight {h W} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {word} {s}
    (hp:0<h) (hl:h≤131070) (nn:N≠0) (ev:N∈K1_14_1.evaluated Crt word s W) :
    (131071-h)*jetDegree N≤W+N.natDegree := by
  let f:=algebraMap Seeds K1_14_3.SeedField
  obtain ⟨a,b,u,d,an,form⟩:=K1_14_1_4.specialized_affine_form Crt
  have chart:specialized Crt N=PadeChart.chart a b u d (doubleMap f N) := by
    have id:=RingHom.congr_fun form N;change specialized Crt N=_ at id
    rw [id]
    change _=(K1_14_1_4.substitute (RingHom.id _) _ _).comp (doubleMap f) N
    rw [K1_14_1_4.substitute_map,RingHom.id_comp]
  have fi:=IsFractionRing.injective Seeds K1_14_3.SeedField
  have nz:doubleMap f N≠0:=(map_ne_zero_iff (doubleMap f) (map_injective _ (map_injective _ fi))).mpr nn

  have spec:=K1_14_1_4.specialized_leading Crt nn
  have total:totalJet (specialized Crt N)=jetDegree N:=by
    rw [chart,chart_total a b u d an nz,HelperWeightCap.native_total f fi]
  by_contra! no
  have pos:0<jetDegree N:=by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at no;omega
  have reduced:totalJet (specialized Crt N)≤jetDegree N-1 := (Pade.totalJet_le ..).mpr (by
    intro j i ne
    have slope:j≤N.natDegree := by
      rw [←spec.1]
      exact le_natDegree_of_ne_zero (show (specialized Crt N).coeff j≠0 from
        fun z=>ne (by rw [z,coeff_zero]))
    by_contra! lt
    have ge:=Nat.mul_le_mul_left (131071-h) (show jetDegree N ≤ i+j by omega)
    rw [mul_add] at ge
    have eq:131071-h=(131071-h-1)+1:=by omega
    have eq':(131071-h)*j=(131071-h-1)*j+j:=by nth_rw 1 [eq];ring
    exact ne (P0_10_1.rawPosition_zero hp hl Crt word ev j i (by omega)))
  omega
private theorem read_positions (P : Finset (ℕ×ℕ)) (V : Submodule FX Jet)
    (u : ℕ) (U : Fin 2 → ℕ)
    (fits : ∀ Q∈V, Q≠0 → seedDegree Q ≤ u ∧ ∀ z, PadeNativeQuotient.axis Q z ≤ U z)
    (lead : ∀ Q∈V, Q≠0 → (Q.natDegree,Q.leadingCoeff.natDegree)∈P) :
    finrank FX V ≤ P.card*area u U := by
  let coord (t:P):↥V→ₗ[FX]Seeds:=(((lcoeff Seeds t.val.2).restrictScalars FX).comp
    ((lcoeff Equation t.val.1).restrictScalars FX)).comp V.subtype
  let read:↥V→ₗ[FX](P→Index u U → FX):=LinearMap.pi fun t =>
    LinearMap.pi fun i => (MvPolynomial.lcoeff FX (expo i)).comp (coord t)
  have inj:Function.Injective read:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro q h
    apply Subtype.ext
    by_contra ne
    have nz:q.val≠0:=ne
    obtain ⟨tot,axes⟩ := fits q.val q.property nz
    let j := q.val.natDegree
    let i := q.val.leadingCoeff.natDegree
    let t:P:=⟨(j,i),lead q.val q.property nz⟩
    have test : (q.val.coeff j).coeff i = 0 := by
      apply MvPolynomial.ext
      intro e
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hn
      have ht : K1_14_1.seedWeight e ≤ u :=
        (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans ((seedDegree_le ..).mp tot j i)
      rw [K1_14_1_5.seedWeight_eq] at ht
      have he (z : Fin 2) : e z ≤ U z :=
        (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans
          ((PadeNativeQuotient.axis_le ..).mp (axes z) j i)
      obtain ⟨a,ha⟩ := exists_idx e he ht
      have hr := congrFun (congrFun (LinearMap.mem_ker.mp h) t) a
      change ((q.val.coeff j).coeff i).coeff (expo a) = 0 at hr
      rw [ha] at hr
      exact hn hr
    dsimp only [j,i] at test
    rw [coeff_natDegree,coeff_natDegree] at test
    exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)) test
  have out:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at out
  simpa only [Module.finrank_pi, idx_card, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] using out

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

theorem bank_rank {h W t:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (s:Shape) (U:Fin 2→ℕ) {N:Jet} (nn:N≠0)
    {d : ℕ} {w : Fin 2 → ℕ}
    (htot : d ≤ seedDegree N) (haxes : ∀ z, w z ≤ PadeNativeQuotient.axis N z)
    (force:∀ P∈rectComplete Crt word s W U,N^t∣centerEval P) :
    let wt:=(131071-h-1)*jetDegree N
    let count:=(cells s h W t (jetDegree N) N.natDegree wt).card
    finrank FX (rectEvaluated Crt word s W U)≤count*
      slots s.U U d w t := by
  classical
  dsimp only
  let step:=131071-h
  let wt:=(step-1)*jetDegree N
  let V:=PadeResidualBank.residual Crt word s W U N t
  let pts:=cells s h W t (jetDegree N) N.natDegree wt
  have restored:=PadeResidualBank.restore Crt word s W U N t force
  let Lmul:=Algebra.lmul FX Jet (N^t)
  have inj:Function.Injective Lmul:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t nn) eq
  have same:finrank FX (rectEvaluated Crt word s W U)=finrank FX V := by
    rw [←restored]
    exact (Submodule.equivMapOfInjective Lmul inj V).finrank_eq.symm
  have src {q:Jet} (mem:q∈V):N^t*q∈rectEvaluated Crt word s W U:=restored ▸ (show
    Lmul q∈V.map Lmul from ⟨q,mem,rfl⟩)
  have totals {Q:Jet} (mem:Q∈V) (nz:Q≠0):t*seedDegree N+seedDegree Q≤s.U := by
    have source:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have deg:seedDegree (N^t*Q)≤s.U:= (seedDegree_le ..).mpr (by
      intro j i
      by_cases z:((N^t*Q).coeff j).coeff i=0
      · simp [z]
      · exact (evaluated_shape Crt word source j i z).2.2)
    rwa [seedDegree_mul (pow_ne_zero _ nn) nz,power_seed nn] at deg
  have axes {Q:Jet} (mem:Q∈V) (nz:Q≠0) (z:Fin 2):
      t*PadeNativeQuotient.axis N z+PadeNativeQuotient.axis Q z≤U z := by
    have cap: PadeNativeQuotient.axis (N^t*Q) z≤U z:=(PadeNativeQuotient.axis_le ..).mpr
      (fun j i=>KoalaRect.rectEvaluated_axis Crt word (src mem) j i z)
    rwa [PadeNativeQuotient.axis_mul (pow_ne_zero _ nn) nz,PadeNativeQuotient.axis_pow nn] at cap
  have leading (Q:Jet) (mem:Q∈V) (nz:Q≠0):(Q.natDegree,Q.leadingCoeff.natDegree)∈pts := by
    let j:=Q.natDegree
    let i:=Q.leadingCoeff.natDegree
    have a:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have jc:jetDegree (N^t*Q)≤s.B:=(jetDegree_le ..).mpr (fun j i ne=>(evaluated_shape Crt word a j i ne).1)
    have sn:=mul_ne_zero (pow_ne_zero t nn) nz
    have top:((N^t*Q).coeff (N^t*Q).natDegree).coeff (N^t*Q).leadingCoeff.natDegree≠0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr sn)
    have lim: (N^t*Q).natDegree≤s.J := (evaluated_shape Crt word a _ _ top).2.1
    rw [jetDegree_mul (pow_ne_zero _ nn) nz,power_jet nn] at jc
    rw [natDegree_mul (pow_ne_zero _ nn) nz,natDegree_pow] at lim
    have total:i+j≤jetDegree Q:=(jetDegree_le ..).mp le_rfl j i (by
      dsimp only [i,j];rw [coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz))
    have bnd:=evaluated_weight hp hl sn a
    rw [jetDegree_mul (pow_ne_zero _ nn) nz,power_jet nn,natDegree_mul (pow_ne_zero _ nn) nz,natDegree_pow] at bnd
    have snat:N.natDegree≤jetDegree N:=P1_7_4_1.own_J_le_B nn
    have paid:step*i+(step-1)*j+t*wt≤W:=by
      have ep:step=step-1+1:=by unfold step;omega
      have xx:step*(t*jetDegree N) = t*wt+t*jetDegree N:=by
        unfold wt
        nth_rw 1 [ep]
        ring
      have yy:step*j=(step-1)*j+j:=by nth_rw 1 [ep];ring
      change step*(t*jetDegree N+jetDegree Q)≤W+(t*N.natDegree+j) at bnd
      rw [mul_add,xx] at bnd
      have z:=Nat.mul_le_mul_left step total
      rw [mul_add,yy] at z
      have h:=Nat.mul_le_mul_left t snat
      omega
    change (j,i)∈cells s h W t (jetDegree N) N.natDegree wt
    rw [cells,ite_eq_left (by omega)]
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change (j,i)∈PadeRank.positions (s.B-t*jetDegree N+1) (s.J-t*N.natDegree+1)
      change t*N.natDegree+j≤s.J at lim
      simp [PadeRank.positions];omega
    · exact Nat.le_sub_of_add_le paid
  rw [same]
  have asum {Q : Jet} (mem:Q∈V) (nz:Q≠0) (z : Fin 2) :
      t*w z + PadeNativeQuotient.axis Q z ≤ U z :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left t (haxes z)) _).trans (axes mem nz z)
  have tsum {Q : Jet} (mem:Q∈V) (nz:Q≠0) : t*d + seedDegree Q ≤ s.U :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left t htot) _).trans (totals mem nz)
  unfold slots
  split
  · apply read_positions pts V _ _ _ leading
    intro Q mem nz
    refine ⟨by have := tsum mem nz; omega, ?_⟩
    intro z
    have := asum mem nz z
    omega
  · rename_i no
    have bot:V=⊥:=le_antisymm (by
      intro Q mem
      by_contra nz
      apply no
      have := tsum mem nz
      have := asum mem nz 0
      have := asum mem nz 1
      omega) bot_le
    rw [bot,finrank_bot,mul_zero]

end Layer89
end
