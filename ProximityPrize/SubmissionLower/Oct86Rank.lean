import ProximityPrize.SubmissionLower.Oct86Pole

/- The physical residual rank argument in R6960RescueSourceReceipt2
   is retained. The coordinate reader enforces both seed bounds. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 22
set_option backward.isDefEq.respectTransparency false
namespace Oct86
open Research6966
open Research6966.HelperBankRank (cells)
open KoalaRect (rectEvaluated rectComplete)
open Polynomial Finset Module
open K1_14 (FX L Seeds Jet Equation Shape)
open K1_14_1 (PoleData CRTLift centerEval evaluated_shape evaluated_mono)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open scoped Polynomial

def slots (u : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (w : Fin 2 → ℕ) (k : ℕ) :=
  if k*d ≤ u ∧ k*w 0 ≤ U 0 ∧ k*w 1 ≤ U 1 then area (u-k*d) (fun z => U z-k*w z) else 0

noncomputable section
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
    (s:Shape) (U:Fin 2→ℕ) {N:Jet} (M:HelperPhysicalModel.Model Crt N) (nn:N≠0)
    {d : ℕ} {w : Fin 2 → ℕ}
    (htot : d ≤ seedDegree N) (haxes : ∀ z, w z ≤ PadeNativeQuotient.axis N z)
    (force:∀ P∈rectComplete Crt word s W U,N^t∣centerEval P) :
    let wt:=RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw
    let count:=(cells s h W t (jetDegree N) N.natDegree wt).card
    finrank FX (rectEvaluated Crt word s W U)≤count*
      slots s.U U d w t := by
  classical
  dsimp only
  let step:=131071-h
  let wt:=RawPhysicalDegree.weight step (step-1) M.raw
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
    have nonzero:K1_14_1_4.rawPosition Crt j i Q≠0 := by
      have top:=K1_14_1_4.specialized_leading Crt nz
      change (((K1_14_1_4.specialized Crt Q).coeff j).coeff i)≠0
      rw [show j=(K1_14_1_4.specialized Crt Q).natDegree from top.1.symm,coeff_natDegree,
        show i=(K1_14_1_4.specialized Crt Q).leadingCoeff.natDegree from top.2.1.symm,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr top.2.2)
    have paid:step*i+(step-1)*j+t*wt≤W := by
      by_contra no
      have bound:V≤(K1_14_1_4.rawPosition Crt j i).ker := by
        apply Submodule.span_le.mpr
        rintro S ⟨P,inSource,id⟩
        by_contra ne
        exact no (M.physical_support hp hl word inSource.1 id j i ne)
      exact nonzero (bound mem)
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

end
end Oct86
