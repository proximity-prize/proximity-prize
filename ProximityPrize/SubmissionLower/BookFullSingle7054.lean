import ProximityPrize.SubmissionLower.BookFullResidue7054
import ProximityPrize.SubmissionLower.BookFullShift7054
import ProximityPrize.SubmissionLower.BookFullScalar7054
import ProximityPrize.SubmissionLower.BookFullHighSeed7054

set_option autoImplicit false
set_option Elab.async false

section FullSingle7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}

open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)

variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}

open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}

variable {h a b g n v : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}

theorem one_order
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n g)
    (hsize : T+h+2 ≤ k+τ)
    (hbase : W+v ≤ S*T + h*n)
    (hcost : τ*m + 3*h*a ≤ v) :
    OrderAt (specialize (mixed a 0 P) z) (liftPoly f) (m+1) := by
  have m0 := (Dpole.monic 0).ne_zero
  apply along (τ:=τ) (mixed_amb hP a 0) hk hW (mixed_phys hp a 0) hdeg hits hcard hhits
    m0 (pow_ne_zero (n-3*a) m0)
  · intro j
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hnode 0 j)
  · exact shifted_pole Crt 0 (first_pole h0 a 0) hres
  · rw [Dpole.degree 0];exact hsize
  · rw [Polynomial.natDegree_pow,Dpole.degree 0]
    have hw : h*n ≤ (n-3*a)*h + 3*h*a := by
      nlinarith [Nat.mul_le_mul_right h (show n ≤ (n-3*a)+3*a by omega)]
    omega


end
end Koala7054.Contact

end FullSingle7054

section FullDecay7054

set_option maxHeartbeats 574000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

private def shiftMap (S:Polynomial Geom):Row 3 →+* Row 3:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))

private theorem shift_partial (S:Polynomial Geom) (i:Fin 3) (P:Row 3) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S):=by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shiftMap,map_add]
    · simp [shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]

private theorem atJet_eq_shift_constant (P : Row 3) (S : (Polynomial Geom)) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 3) (R := (Polynomial Geom))
  let g : Fin 3 → Row 3 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]
theorem orderAt_vanishes {P : Row 3} {S : (Polynomial Geom)} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega

lemma step_vanish (i : Fin 3) {T : Row 3} {S : Polynomial Geom}
    (h : OrderAt T S (m+1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
  omega

lemma row_partial (P : Source2) (i : Fin 3) (z : K) :
    specialize (MvPolynomial.pderiv i P) z = MvPolynomial.pderiv i (specialize P z) := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]

lemma zero_at (P : Source2) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize P z) (liftPoly σ) 1) : evalAt2 P z σ = 0 := by
  have h0 := orderAt_vanishes (by decide) h
  rwa [atJet_eq] at h0


end
end Koala7054.Contact

end FullDecay7054

section FullTransport7054

set_option maxHeartbeats 682000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}


abbrev entry (P : Source2) : Jets5 := pack BaseField (sourceToPoly5 P)

lemma label_z (P : Source2) :
    MvPolynomial.pderiv 3 (entry P) = entry (src 0 P) := by
  have h := pack_z_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseZ,hasse_seed] at h
  simpa [entry] using h

lemma label_v (P : Source2) :
    MvPolynomial.pderiv 4 (entry P) = entry (src 1 P) := by
  have h := pack_v_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseV,hasse_seed] at h
  simpa [entry] using h

def head3 (i : Fin 3) : Fin 5 := i.castSucc.castSucc

lemma on_seed (i : Fin 3) (u : SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly5,pack_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
    simp

lemma on_coefficient (i : Fin 3) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | monomial m r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) :=
      by simp [polySeedToPoly5]
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      MvPolynomial.pderiv_mul,on_seed,pack_C]
    simp [MvPolynomial.pderiv_pow]

lemma head_entry (j : Fin 3) : entry (MvPolynomial.X j) = MvPolynomial.X (head3 j) := by
  fin_cases j <;> simp [entry,head3,sourceToPoly5,pack_C]

lemma head_partial (i : Fin 3) (P : Source2) :
    MvPolynomial.pderiv (head3 i) (entry P) = entry (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry,sourceToPoly5] using on_coefficient i r
  | add f g hf hg =>
    unfold entry at *
    rw [map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
        entry (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry]
      by_cases h : j = i
      · subst j;simp [entry]
      have hj : head3 j ≠ head3 i := fun eq => h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
      rw [MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
      simp [entry]
    unfold entry at *
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
      map_add,map_mul,map_mul,map_mul,map_mul]


end
end Koala7054.Contact

end FullTransport7054

section FullWord7054

set_option maxHeartbeats 730000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}


lemma entry_steps (P : Source2) (a b : ℕ) :
    entry (mixed a b P) = mix a b (entry P) := by
  induction b with
  | zero =>
    simp only [mixed,mix,Function.iterate_zero_apply]
    induction a with
    | zero => rfl
    | succ a ha => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ha,label_z]
  | succ b hb =>
    rw [←v_mix,←hb,label_v]
    simp [mixed,Function.iterate_succ_apply']

def Propagates (z : K) (σ : Polynomial K) (e q₀ m : ℕ) (q : Jets5) :=
  ∀ a b d : ℕ, e*d+q₀*(a+b) ≤ m → ∃ P : Source2, mix a b q = entry P ∧
    OrderAt (specialize P z) (liftPoly σ) (d+1)

variable {q : Jets5} {q₀ : ℕ}

lemma Propagates.down (hP : Propagates z σ e q₀ m q) (i : Fin 5) (hn : stepWt e q₀ i + n ≤ m) :
    Propagates z σ e q₀ n (MvPolynomial.pderiv i q) := by
  intro a b d h
  rw [←dmix]
  by_cases hi : i.val < 3
  · let j : Fin 3 := ⟨i.val,hi⟩
    have he : i = head3 j := Fin.ext rfl
    rw [stepWt,if_pos hi] at hn
    obtain ⟨P,heq,hord⟩ := hP a b (d+1) (by rw [Nat.mul_succ];omega)
    refine ⟨MvPolynomial.pderiv j P,by rw [heq,he,head_partial],?_⟩
    rw [row_partial]
    exact step_vanish _ hord
  rw [stepWt,if_neg hi] at hn
  have he : i = 3 ∨ i = 4 := by omega
  rcases he with rfl | rfl
  · rw [z_mix]
    exact hP (a+1) b d (by rw [show a+1+b = a+b+1 by omega,Nat.mul_succ];omega)
  · rw [v_mix]
    exact hP a (b+1) d (by rw [show a+(b+1) = a+b+1 by omega,Nat.mul_succ];omega)

lemma Propagates.word (hP : Propagates z σ e q₀ m q) (w : List (Fin 5)) (hn : wordWt e q₀ w + n ≤ m) :
    Propagates z σ e q₀ n (iterateD w q) := by
  induction w generalizing n with
  | nil => exact fun a b d h => hP a b d (by omega)
  | cons i w hw =>
    rw [iterateD]
    have he : wordWt e q₀ (i::w) = stepWt e q₀ i + wordWt e q₀ w := by simp [wordWt]
    exact (hw (n:=stepWt e q₀ i+n) (by omega)).down i le_rfl

variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
  {γ : K} {A : Finset K}

lemma Propagates.here (hP : Propagates (M.label γ) (F.scalar γ) e q₀ m q) :
    q ∈ liftIdeal (mark M F γ) := by
  obtain ⟨P,he,hord⟩ := hP 0 0 0 (by simp)
  change q = entry P at he
  rw [he,entry,mem_pack,mark,point,mem_locus]
  apply RingHom.mem_ker.mpr
  change MvPolynomial.aeval (jetPoint M F γ) (specFrob (sourceToPoly5 P)) = 0
  rw [aeval_jetPoint_specFrob,zero_at _ _ _ hord,map_zero]

theorem dense_of_order {C : Koala7014.Bezout4Cap.Class4}
    (hs : Size (sourceToPoly5 P) C b)
    (hc : ∀ γ ∈ A, ∀ i j d : ℕ, e*d+q₀*(i+j) ≤ m →
      OrderAt (specialize (mixed i j P) (M.label γ)) (liftPoly (F.scalar γ)) (d+1)) :
    sourceToPoly5 P ∈ dense M F A C b e q₀ m := by
  refine ⟨hs,?_⟩
  intro γ hγ w hw
  have hp : Propagates (M.label γ) (F.scalar γ) e q₀ m (entry P) :=
    fun i j d h => ⟨_,(entry_steps P i j).symm,hc γ hγ i j d h⟩
  exact (hp.word w (n:=0) hw).here


end
end Koala7054.Contact

end FullWord7054
