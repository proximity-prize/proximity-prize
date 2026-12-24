import ProximityPrize.SubmissionLower.UltraPhysicalFraction
import ProximityPrize.SubmissionLower.BookFullRounded7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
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


def PropagatesFrac (z : K) (σ : Polynomial K) (ss tt m : ℕ) (q : Jets5) :=
  ∀ a b d : ℕ, ss*d+tt*(a+b) ≤ m → ∃ P : Source2, mix a b q = entry P ∧
    OrderAt (specialize P z) (liftPoly σ) (d+1)

variable {q : Jets5} {ss tt : ℕ}

lemma PropagatesFrac.down (hP : PropagatesFrac z σ ss tt m q) (i : Fin 5) (hn : stepWtFrac ss tt i + n ≤ m) :
    PropagatesFrac z σ ss tt n (MvPolynomial.pderiv i q) := by
  intro a b d h
  rw [←dmix]
  by_cases hi : i.val < 3
  · let j : Fin 3 := ⟨i.val,hi⟩
    have he : i = head3 j := Fin.ext rfl
    rw [stepWtFrac,if_pos hi] at hn
    obtain ⟨P,heq,hord⟩ := hP a b (d+1) (by rw [Nat.mul_succ];omega)
    refine ⟨MvPolynomial.pderiv j P,by rw [heq,he,head_partial],?_⟩
    rw [row_partial]
    exact step_vanish _ hord
  rw [stepWtFrac,if_neg hi] at hn
  have he : i = 3 ∨ i = 4 := by omega
  rcases he with rfl | rfl
  · rw [z_mix]
    exact hP _ _ _ (by rw [show a+1+b = (a+b)+1 by omega, Nat.mul_succ];omega)
  · rw [v_mix]
    exact hP _ _ _ (by rw [show a+(b+1) = (a+b)+1 by omega, Nat.mul_succ];omega)

lemma PropagatesFrac.word (hP : PropagatesFrac z σ ss tt m q) (w : List (Fin 5)) (hn : wordWtFrac ss tt w + n ≤ m) :
    PropagatesFrac z σ ss tt n (iterateD w q) := by
  induction w generalizing n with
  | nil => exact fun a b d h => hP a b d (by omega)
  | cons i w hw =>
    rw [iterateD]
    have he : wordWtFrac ss tt (i::w) = stepWtFrac ss tt i + wordWtFrac ss tt w := by simp [wordWtFrac]
    exact (hw (n:=stepWtFrac ss tt i+n) (by omega)).down i le_rfl

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
  {γ : K} {A : Finset K}

lemma PropagatesFrac.here (hP : PropagatesFrac (M.label γ) (F.scalar γ) ss tt m q) :
    q ∈ liftIdeal (mark M F γ) := by
  obtain ⟨P,he,hord⟩ := hP 0 0 0 (by simp)
  change q = entry P at he
  rw [he,entry,mem_pack,mark,point,mem_locus]
  apply RingHom.mem_ker.mpr
  change MvPolynomial.aeval (jetPoint M F γ) (specFrob (sourceToPoly5 P)) = 0
  rw [aeval_jetPoint_specFrob,zero_at _ _ _ hord,map_zero]

theorem dense_of_orderFrac {C : Koala7014.Bezout4Cap.Class4}
    (hs : Size (sourceToPoly5 P) C b)
    (hc : ∀ γ ∈ A, ∀ i j d : ℕ, ss*d+tt*(i+j) ≤ m →
      OrderAt (specialize (mixed i j P) (M.label γ)) (liftPoly (F.scalar γ)) (d+1)) :
    sourceToPoly5 P ∈ denseFrac M F A C b ss tt m := by
  refine ⟨hs,?_⟩
  intro γ hγ w hw
  have hp : PropagatesFrac (M.label γ) (F.scalar γ) ss tt m (entry P) :=
    fun i j d h => ⟨_,(entry_steps P i j).symm,hc γ hγ i j d h⟩
  exact (hp.word w (n:=0) hw).here


lemma frac_spend {τ s ss tt i j d m v : ℕ}
    (ht : 0 < tt) (hprice : τ*tt ≤ ss*s)
    (hd : ss*d+tt*(i+j) ≤ tt*m) (hm : s*m ≤ v) :
    τ*d+s*(i+j) ≤ v := by
  have h : (τ*d+s*(i+j))*tt ≤ v*tt := by
    calc
      _ = (τ*tt)*d+s*(tt*(i+j)) := by ring
      _ ≤ (ss*s)*d+s*(tt*(i+j)) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hprice) _
      _ = s*(ss*d+tt*(i+j)) := by ring
      _ ≤ s*(tt*m) := Nat.mul_le_mul_left _ hd
      _ = (s*m)*tt := by ring
      _ ≤ v*tt := Nat.mul_le_mul_right _ hm
  exact Nat.le_of_mul_le_mul_right h ht

open Koala7000.FloorBeforeFrob (sourceToPoly5_caps sourceToPoly5_ne_zero)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7000.IsolatedJet22J (p7000)
open Koala7054.Columns

theorem rounded_windowFrac {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    {D w S A B g f v ss tt : ℕ}
    (ht : 0 < tt)
    (hprice : (47729+M.overhead.toNat)*tt ≤ ss*(3*M.overhead.toNat))
    (hm : (3*M.overhead.toNat)*m ≤ v)
    (hv : v < S*178798+2*M.overhead.toNat*(D+w))
    (hp : Budget M.overhead.toNat S 178798 (b7000+M.overhead.toNat) D w w (w/2)
      g f A B (v)) :
    Window (denseFrac M F Γ (cap4OfRow D w w (w/2), A) B ss tt (tt*m)) g f := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]

  obtain ⟨P,hpne,hamb,hphys,h0,h1⟩ := two_donor hhlo hhhi Dpole Crt wordL S 178798
    (b7000+h) D w w (w/2) g f A B (v) hp
  have hall (a : ℕ) (ha : a ≤ g) (b : ℕ) (hb : b ≤ f) :
      sourceToPoly5 (mixed a b P) ∈ denseFrac M F Γ (cap4OfRow D w w (w/2), A) B ss tt (tt*m) := by
    obtain ⟨hdeg,hcap⟩ := sourceToPoly5_caps
      (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed_amb hamb a b))
    apply dense_of_orderFrac ⟨hdeg,hcap⟩
    intro γ hγ i j d hd
    have hk : b7000 = 131071 := rfl
    apply two_order (τ:=47729+h) (v:=v) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 ha hb
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · exact frac_spend ht hprice hd hm
  refine ⟨_,sourceToPoly5_ne_zero hpne,hall 0 (Nat.zero_le _) 0 (Nat.zero_le _),?_⟩
  intro a ha b hb
  exact ⟨_,hall a ha b hb,entry_steps P a b⟩

#print axioms rounded_windowFrac
end
end Koala7054.Contact
