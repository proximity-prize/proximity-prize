import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

namespace Koala6980.Filtration
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
open Finset Module
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open scoped Polynomial BigOperators Differential
open Polynomial
private theorem read_positions {F77 R77 : Type*} [Field F77] [CommRing R77] [Algebra F77 R77]
    (P:Finset (ℕ×ℕ)) (V:Submodule F77 (Polynomial (Polynomial R77)))
    (slots:Submodule F77 R77) [FiniteDimensional F77 slots]
    (fits:∀ Q∈V,∀ j i,(Q.coeff j).coeff i∈slots)
    (lead:∀ Q∈V,Q≠0 → (Q.natDegree,Q.leadingCoeff.natDegree)∈P) :
    finrank F77 V≤P.card*finrank F77 slots := by
  let coord (t:P):↥V→ₗ[F77]R77:=(((lcoeff R77 t.val.2).restrictScalars F77).comp
    ((lcoeff (Polynomial R77) t.val.1).restrictScalars F77)).comp V.subtype
  let read:↥V→ₗ[F77](P→slots):=LinearMap.pi (fun t=>(coord t).codRestrict _ (fun Q=>fits Q.val Q.property ..))
  have inj:Function.Injective read:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro q h
    apply Subtype.ext
    by_contra ne
    have nz:q.val≠0:=ne
    let t:P:=⟨(q.val.natDegree,q.val.leadingCoeff.natDegree),lead q.val q.property nz⟩
    have test:=congrArg (fun v:P→slots=>(v t).val) (LinearMap.mem_ker.mp h)
    change (q.val.coeff q.val.natDegree).coeff q.val.leadingCoeff.natDegree=0 at test
    rw [coeff_natDegree,coeff_natDegree] at test
    exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)) test
  have out:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at out
  exact out

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

def room (B J U a s t : ℕ) : ℕ :=
  if t*a≤B ∧ t≤J ∧ t*s≤U then
    (∑ j ∈ range (J-t+1), (B-t*a+1-j))*triangle (U-t*s)
  else 0

theorem room_bound {B J U a s t : ℕ} {G : Jet} (gn : G ≠ 0) (gd : G.natDegree = 1)
    (ga : a ≤ jetDegree G) (gs : s ≤ seedDegree G) (W : Submodule FX Jet)
    (fits : ∀ x ∈ W, x ≠ 0 →
      G^t ∣ x ∧ jetDegree x ≤ B ∧ x.natDegree ≤ J ∧ seedDegree x ≤ U) :
    finrank FX W ≤ room B J U a s t := by
  classical
  let mult := Algebra.lmul FX Jet (G^t)
  let V := W.comap mult
  have restored : V.map mult = W := by
    refine le_antisymm (Submodule.map_comap_le ..) ?_
    intro x hx
    by_cases h : x = 0
    · rw [h]; exact Submodule.zero_mem _
    obtain ⟨q,rfl⟩ := (fits x hx h).1
    exact ⟨q, hx, rfl⟩
  have inj:Function.Injective mult:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t gn) eq
  have same : finrank FX W = finrank FX V := by
    rw [←restored];exact (Submodule.equivMapOfInjective mult inj V).finrank_eq.symm
  have bounds {Q : Jet} (mem : Q ∈ V) (nz : Q ≠ 0) :
      t*a+jetDegree Q ≤ B ∧ t+Q.natDegree ≤ J ∧ t*s+seedDegree Q ≤ U := by
    have hv := (fits (G^t*Q) mem (mul_ne_zero (pow_ne_zero t gn) nz)).2
    rw [jetDegree_mul (pow_ne_zero _ gn) nz, power_jet gn,
      natDegree_mul (pow_ne_zero _ gn) nz,natDegree_pow,gd,mul_one,
      seedDegree_mul (pow_ne_zero _ gn) nz,power_seed gn] at hv
    exact ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left t ga) _).trans hv.1,hv.2.1,
      (Nat.add_le_add_right (Nat.mul_le_mul_left t gs) _).trans hv.2.2⟩
  rw [same, room]
  split
  · let pts := (range (J-t+1)).biUnion fun j => (range (B-t*a+1-j)).image (Prod.mk j)
    have card : pts.card = ∑ j ∈ range (J-t+1), (B-t*a+1-j) := by
      unfold pts
      rw [card_biUnion]
      · apply sum_congr rfl;intro j _
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_range]
      · intro i _ j _ ne
        rw [Function.onFun,disjoint_left]
        simp only [mem_image]
        rintro x ⟨q,_,rfl⟩ ⟨r,_,e⟩
        exact ne (Prod.mk.inj e.symm).1
    have bound := read_positions pts V (MvPolynomial.restrictTotalDegree (Fin 2) FX (U-t*s)) (by
      intro Q mem j i
      apply (MvPolynomial.mem_restrictTotalDegree ..).mpr
      by_cases zero:Q=0
      · simp [zero]
      · have lim:=bounds mem zero
        exact (seedDegree_le ..).mp (by omega : seedDegree Q≤U-t*s) j i) (by
      intro Q mem nz
      have lim:=bounds mem nz
      have top := (jetDegree_le Q _).mp le_rfl Q.natDegree Q.leadingCoeff.natDegree (by
        rw [coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz))
      exact mem_biUnion.mpr ⟨_,mem_range.mpr (show Q.natDegree < _ by omega),
        mem_image.mpr ⟨_,mem_range.mpr (show Q.leadingCoeff.natDegree < _ by omega),rfl⟩⟩)
    rwa [card,K1_14_2_1_2.seed_finrank] at bound
  · rename_i h
    have bot : V = ⊥ := le_antisymm (by
      intro x hx
      rw [Submodule.mem_bot]
      by_contra nz
      have := bounds hx nz;omega) bot_le
    rw [bot,finrank_bot]
end
end Koala6980.Filtration
