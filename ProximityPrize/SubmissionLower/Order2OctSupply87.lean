import ProximityPrize.SubmissionLower.Order2PeelBridge
import ProximityPrize.SubmissionLower.Order2OctPole87

section MergedOrder2OctInsert87
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

open Oct86 Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open ProximityPrize.SubmissionLower.PeelRankLB
open K1_14_1 (nodeL)
private theorem coeffAt2_C_C_mul_liftJet2 (s : SeedPoly) (Q : JetPoly 2 L)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) e a u =
      s.coeff u * jetCoeff Q e a := by
  unfold coeffAt2 jetCoeff liftJet2
  rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  change (s * ((MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)) Q).coeff e).coeff a).coeff u = _
  rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    mul_comm s, MvPolynomial.coeff_C_mul, mul_comm]

private theorem seedSlice2_C_C_mul_liftJet2 (u : Fin 2 →₀ ℕ) (s : SeedPoly) (Q : JetPoly 2 L) :
    seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) = (s.coeff u) • Q := by
  apply MvPolynomial.ext; intro e
  ext a
  change jetCoeff (seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q)) e a =
    jetCoeff ((s.coeff u) • Q) e a
  rw [jetCoeff_seedSlice2, coeffAt2_C_C_mul_liftJet2, jetCoeff_smul]


private def encode (u : Exponent) : Source2 →ₗ[L] Source2 :=
  (Algebra.lmul L Source2 (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u 1)))).comp
    (liftJet2.toLinearMap.comp (seedSlice2 0))

private theorem decode (u v : Exponent) (P : Source2) :
    seedSlice2 v (encode u P) = if u = v then seedSlice2 0 P else 0 := by
  simp only [encode, LinearMap.comp_apply, show ∀ x y: Source2, Algebra.lmul L Source2 x y = x*y from fun _ _ => rfl, AlgHom.toLinearMap_apply]
  rw [seedSlice2_C_C_mul_liftJet2, MvPolynomial.coeff_monomial]
  split <;> simp_all

private theorem seedZero {h m B J W : ℕ} {word:I → L}
    {P : Source2} (hP:P ∈ contacted2 h word m B J 0 W) (zero:seedSlice2 0 P = 0) : P=0 := by
  apply MvPolynomial.ext;intro e
  apply Polynomial.ext;intro a
  apply MvPolynomial.ext;intro u
  change coeffAt2 P e a u = coeffAt2 0 e a u
  rw [coeffAt2_zero]
  by_cases z:u=0
  · rw [z, ← jetCoeff_seedSlice2, zero,jetCoeff_zero]
  apply hP.1
  intro he
  have hw:=he.2.2.1
  rw [K1_14_1_7_2.seedWeight_add 0] at hw
  change u 0+u 1 ≤ 0 at hw
  apply z
  ext i
  fin_cases i
  · change u 0 = 0
    omega
  · change u 1 = 0
    omega

private theorem encode_mem {h m B J U W x : ℕ} {word:I → L}
    {P : Source2} (hP:P ∈ contacted2 h word m B J 0 W)
    (k:Index U fun _=>x) :
    encode (expo k) P ∈ contacted2 h word m B J U W ∧ Clipped2 x (encode (expo k) P) := by
  have supp (e:Fin 3 →₀ ℕ) (a:ℕ) (u:Exponent)
      (ne:coeffAt2 (encode (expo k) P) e a u ≠ 0) : expo k = u ∧ trueEligible2 h B J U W e a u := by
    rw [←jetCoeff_seedSlice2,decode] at ne
    split at ne
    · rename_i eq
      rw [jetCoeff_seedSlice2] at ne
      have h := not_not.mp (mt (hP.1 e a 0) ne)
      refine ⟨eq,h.1,h.2.1,?_,h.2.2.2⟩
      rw [←eq,K1_14_1_7_2.seedWeight_add 0]
      simpa only [expo_apply,show otherBlock 0=1 from rfl] using k.property
    · exact (ne (jetCoeff_zero ..)).elim
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e a u hh
    by_contra hn
    exact hh (supp e a u hn).2
  · intro i e a u hl
    rw [←jetCoeff_seedSlice2,seedSlice2_atPhysical2,decode]
    split
    · rw [←seedSlice2_atPhysical2,jetCoeff_seedSlice2]
      exact hP.2 i e a 0 hl
    · rw [map_zero,jetCoeff_zero]
  · intro e a u hu i
    rw [←(supp e a u hu).1,expo_apply]
    exact Nat.le_of_lt_succ (k.val i).isLt

def insertSeeds {h m B J U W x : ℕ} {word:I → L} :
    (Index U (fun _=>x) → ↥(contacted2 h word m B J 0 W)) →ₗ[L] Source2 :=
  ∑ k, (encode (expo k)).comp
    ((contacted2 h word m B J 0 W).subtype.comp (LinearMap.proj k))

theorem insertSeeds_mem {h m B J W : ℕ} {word:I → L} (U x : ℕ)
    (Q:Index U (fun _=>x) → ↥(contacted2 h word m B J 0 W)) :
    insertSeeds Q ∈ contacted2 h word m B J U W ∧ Clipped2 x (insertSeeds Q) := by
  have eq : insertSeeds Q = ∑ k, encode (expo k) (Q k).val := by
    rw [insertSeeds,LinearMap.sum_apply]; rfl
  rw [eq]
  constructor
  · exact Submodule.sum_mem _ (fun k _ => (encode_mem (Q k).property k).1)
  · intro e a u hu
    unfold sourceCoeff2 at hu
    simp only [MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff] at hu
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact (encode_mem (Q k).property k).2 e a u hk
theorem insertSeeds_inj (h m B J U W x : ℕ) (word:I → L) :
    Function.Injective (insertSeeds (h:=h) (m:=m) (B:=B) (J:=J) (U:=U) (W:=W) (x:=x) (word:=word)) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro Q hQ
  rw [Submodule.mem_bot]
  funext k
  apply Subtype.ext
  apply seedZero (Q k).property
  have hh := congrArg (seedSlice2 (expo k)) (LinearMap.mem_ker.mp hQ)
  rw [insertSeeds,LinearMap.sum_apply,map_sum,map_zero] at hh
  change (∑ i, seedSlice2 (expo k) (encode (expo i) (Q i).val)) = 0 at hh
  simp only [decode,(expo_injective U (fun _=>x)).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  exact hh

end
end Koala6971.Order2

end MergedOrder2OctInsert87

section MergedOrder2OctSupply87
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

open Oct86 Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB

theorem evaluated2_sum_ge_clip87 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W x : ℕ}
    (hx : x ≤ U) (hw : rawWidthCond2 h B J W) :
    area3 U x x * rawSlotVolume2 h B J W ≤
      Fintype.card I * (area3 U x x * peelLB 2 m B J) +
      2 * h * (x + 1) * moment89 B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  let A := contacted2 h word m B J 0 W
  let V := (insertSeeds (h:=h) (m:=m) (B:=B) (J:=J) (U:=U) (W:=W) (x:=x) (word:=word)).range
  haveI : Module.Finite L A := contacted2_finite h word m B J 0 W
  have hdim : Module.finrank L V = area3 U x x * Module.finrank L A := by
    unfold V
    rw [LinearMap.finrank_range_of_inj (insertSeeds_inj h m B J U W x word)]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,idx_card,nsmul_eq_mul]
    rfl
  have hav : V ≤ contacted2 h word m B J U W := by
    rintro _ ⟨Q,rfl⟩
    exact (insertSeeds_mem U x Q).1
  have hv : ∀ P∈V, Clipped2 x P := by
    rintro _ ⟨Q,rfl⟩
    exact (insertSeeds_mem U x Q).2
  haveI : Module.Finite L (contacted2 h word m B J U W) := contacted2_finite h word m B J U W
  haveI : IsNoetherian L (contacted2 h word m B J U W) := isNoetherian_of_isNoetherianRing_of_finite L _
  haveI : Module.Finite L V :=
    Module.Finite.of_injective (Submodule.inclusion hav) (Submodule.inclusion_injective hav)
  have hpole := pole_clip87 hpos hchar Crt word m B J U W x hx V hav hv
  rw [hdim] at hpole
  have hamb := finrank_ambient2 (U:=0) (by omega) hw
  have hphys := physical_codim_le2_peel (h:=h) (m:=m) (B:=B) (J:=J) (U:=0) (W:=W) word
  rw [←hamb] at hphys
  simp only [rawVolume2,poleCredit2,show triangle 0=1 from rfl,one_mul] at hphys
  have t := Nat.mul_le_mul_left (area3 U x x) hphys
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ (Fintype.card I),Nat.mul_comm _ (2*h*poleRows2 B J)] at t
  have htel := telescope2 hhi Crt word m B J U W
  unfold A at hpole
  omega

end
end Koala6971.Order2


end MergedOrder2OctSupply87
