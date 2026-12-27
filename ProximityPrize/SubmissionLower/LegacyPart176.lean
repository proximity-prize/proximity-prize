-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart175
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {h g n : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source2}
lemma step_seed (i : Fin 2) (a : ℕ) (P : Source2) :
    src i (sourceHasse2 i a P) = (a+1) • sourceHasse2 i (a+1) P := by
  rw [← hasse_seed]
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro b
  apply MvPolynomial.ext; intro s
  change coeffAt2 (sourceHasse2 i 1 (sourceHasse2 i a P)) e b s =
    coeffAt2 ((a+1) • sourceHasse2 i (a+1) P) e b s
  rw [← Nat.cast_smul_eq_nsmul L,Koala6971.Order2.coeffAt2_smul,
    coeffAt2_sourceHasse2,seedCoeff_coeff_eq,Nat.choose_one_right]
  change _ * coeffAt2 (sourceHasse2 i a P) e b (s + Finsupp.single i 1) = _
  rw [coeffAt2_sourceHasse2,seedCoeff_coeff_eq,coeffAt2_sourceHasse2,seedCoeff_coeff_eq,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc s,← Finsupp.single_add,
    add_comm 1 a,← add_assoc,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul]
  have hk := Nat.choose_mul_succ_eq (s i+a) a
  rw [show s i+a+1-a = s i+1 by omega,mul_comm _ (s i+a+1),
    Nat.add_one_mul_choose_eq] at hk
  rw [show s i+1+a = s i+a+1 by omega,mul_comm (s i+1),← hk,mul_comm _ (a+1)]
lemma nsmul_src (i : Fin 2) (a : ℕ) (P : Source2) :
    src i (a • P) = a • src i P := by
  induction a with
  | zero => simp
  | succ a ih => rw [succ_nsmul,(src i).map_add,ih,succ_nsmul]
lemma iter_seed (i : Fin 2) (a : ℕ) (P : Source2) :
    (src i)^[a] P = a.factorial • sourceHasse2 i a P := by
  induction a with
  | zero => simp [hasse_id]
  | succ a ih =>
    rw [Function.iterate_succ_apply',ih,nsmul_src,step_seed,smul_smul,
      Nat.factorial_succ,mul_comm]
lemma validAt.of_high (hv : P ∈ singleBlockPoleSliceSpace Crt i n g)
    {a : ℕ} (ha : a ≤ g) :
    validAt (D.block i) (singleLift i Crt) n ((src i)^[a] P) := by
  have hq := mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hv
  have h0 : MvPolynomial.C ((block (D.block i))^n) ∣ shift (D.block i)
      (singleLift i Crt) (sourceHasse2 i a P) := hq a ha
  rw [map_pow] at h0
  rw [validAt,iter_seed,map_nsmul,nsmul_eq_mul]
  exact dvd_mul_of_dvd_right h0 _
lemma first_high (hv : P ∈ singleBlockPoleSliceSpace Crt 0 n g)
    {a : ℕ} (ha : a ≤ g) (b l j : ℕ) :
    validAt (D.block 0) (singleLift 0 Crt) (n-3*l) (mixed l j (mixed a b P)) := by
  rw [mixed,(seed_comm 1 0).iterate_iterate j l,mixed,← Function.iterate_add_apply,
    (seed_comm 1 0).iterate_iterate (j+b) a P]
  exact (validAt.of_high (keep_slice hv (j+b)) ha).seed_pow (D.monic 0).ne_zero 0 l
lemma second_high (hv : P ∈ singleBlockPoleSliceSpace Crt 1 n g)
    {b : ℕ} (hb : b ≤ g) (a l j : ℕ) :
    validAt (D.block 1) (singleLift 1 Crt) (n-3*j) (mixed l j (mixed a b P)) := by
  rw [mixed,mixed,(seed_comm 0 1).iterate_iterate l b,← Function.iterate_add_apply (src 0) l a P]
  exact (validAt.of_high (keep_slice hv (l+a)) hb).seed_pow (D.monic 1).ne_zero 1 j
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open Koala6971.Order2 (cubic_remainder_dvd)
abbrev atL (P : Source2) (z : K) (sℓ : Polynomial L) : Polynomial L :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![sℓ, sℓ.derivative, hasse2 sℓ] P
theorem contact_lift {word : I → L} {m : ℕ} {P : Source2} (hP : P ∈ physical2 word m)
    (z : K) (S : Polynomial L) (k : I) (hhit : (S).eval (nodeL k) = word k) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ atL P z S := by
  let x := nodeL k
  let r := word k
  let sL := S
  let t : Polynomial L := Polynomial.X - Polynomial.C x
  let η : Polynomial L := sL - Polynomial.C r - t * sL.derivative + t ^ 2 * hasse2 sL
  have hη : t ^ 3 ∣ η := cubic_remainder_dvd sL x r hhit
  let baseEv : Polynomial SeedPoly →+* Polynomial L :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
  let evPhys : Source2 →+* Polynomial L :=
    MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL]
  have hcomp : evPhys (atPhysical2 x r P) = atL P z S := by
    have hbase_comp : ∀ q : Polynomial SeedPoly,
        baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _) q) = q.map (evalSeedAt z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.map_add, hp₁, hp₂]
      | monomial n c =>
        rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial]
        change baseEv (Polynomial.C c * (Polynomial.X + Polynomial.C (MvPolynomial.C x)) ^ n) =
          (Polynomial.monomial n c).map (evalSeedAt z)
        simp only [map_mul, map_pow, map_add, baseEv, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, Polynomial.map_monomial, t]
        have hce : evalSeedAt z (MvPolynomial.C x) = x := by simp [evalSeedAt]
        rw [hce, sub_add_cancel, Polynomial.C_mul_X_pow_eq_monomial]
    have hhom : evPhys.comp (atPhysical2 x r).toRingHom =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![sL, sL.derivative, hasse2 sL] := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : atPhysical2 x r (MvPolynomial.C q) =
            MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
              (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
              (fun _ => Commute.all _ _) q) := by
          simp only [atPhysical2, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
            MvPolynomial.map_C, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
          rfl
        change evPhys (atPhysical2 x r (MvPolynomial.C q)) = _
        rw [h1]
        simp only [evPhys, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
        exact hbase_comp q
      · intro j
        fin_cases j
        · have h1 : atPhysical2 x r (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
            simp [atPhysical2]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero]
          change evPhys (atPhysical2 x r (MvPolynomial.X 0)) = sL
          rw [h1]
          simp only [evPhys, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, baseEv, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, η]
          have hcr : evalSeedAt z (MvPolynomial.C r) = r := by simp [evalSeedAt]
          rw [hcr]; ring
        · simp [atPhysical2, evPhys]
        · simp [atPhysical2, evPhys]
    exact RingHom.congr_fun hhom P
  rw [← hcomp]
  let Q := atPhysical2 x r P
  change t ^ m ∣ evPhys Q
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e _
  change t ^ m ∣ MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
  rw [MvPolynomial.eval₂Hom_monomial]
  have he : baseEv (Q.coeff e) = ∑ a ∈ (Q.coeff e).support,
      Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a := by
    dsimp only [baseEv]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    rfl
  rw [he, Finset.sum_mul]
  apply Finset.dvd_sum
  intro a _
  by_cases hlt : a + 3 * e 0 < m
  · have hzero : (Q.coeff e).coeff a = 0 := by
      apply MvPolynomial.ext
      intro u
      simpa [coeffAt2, Q] using hP k e a u hlt
    simp [hzero]
  · have hge : m ≤ a + 3 * e 0 := by omega
    have hprod : t ^ (3 * e 0) ∣ e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
    have hmul : t ^ (a + 3 * e 0) ∣
        Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a *
          e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t ^ a) hprod) _
    exact (pow_dvd_pow t hge).trans hmul
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {τ : ℕ}
private def LineBound (τ : ℕ) (F:Polynomial (Polynomial Geom)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + τ * j
private theorem lineBound_mul {F G:Polynomial (Polynomial Geom)} {a b:ℕ}
    (hF:LineBound τ F a) (hG:LineBound τ G b):LineBound τ (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega
private theorem lineBound_C (f:Polynomial Geom) {a:ℕ} (hf:f.natDegree ≤ a) :
    LineBound τ (Polynomial.C f) a:=by
  intro j
  by_cases h:j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C,h]
private theorem lineBound_prod {ι:Type*} (A:Finset ι)
    (f:ι → Polynomial (Polynomial Geom)) (b:ι → ℕ) (hf: ∀ i ∈ A,LineBound τ (f i) (b i)) :
    LineBound τ (∏ i ∈ A,f i) (∑ i ∈ A,b i):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact lineBound_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
private theorem lineBound_pow {f:Polynomial (Polynomial Geom)} {b:ℕ}
    (hf:LineBound τ f b) (n:ℕ):LineBound τ (f ^ n) (b * n):=by
  induction n with
  | zero => simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact lineBound_mul ih hf
theorem line_degree {k : ℕ} (hk : 2 ≤ k) (Q:Row 3) (T U:Polynomial Geom) (t:ℕ)
    (hQ : ∀ a ∈ Q.support, (Q.coeff a).natDegree + ∑ i ∈ a.support, (k - i.val) * a i ≤ t) (hT:T.natDegree ≤ k) (hU:U.natDegree ≤ k + τ)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + τ * j:=by
  let b (i:Fin 3):ℕ:=k - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):LineBound τ (F i) (b i):=by
    intro j0
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + τ:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change k + τ - i.val ≤ (k - i.val) + τ
      omega
    change ((F i).coeff j0).natDegree ≤ b i + τ * j0
    rw [show F i = _ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases h0:j0 = 0
    · simpa [h0] using ht
    · by_cases h1:j0 = 1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm:=lineBound_mul (lineBound_C (Q.coeff a) le_rfl)
    (lineBound_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => lineBound_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
lemma coeff_dvd (F : Polynomial (Polynomial L)) {q : Polynomial L} (hq : q ≠ 0)
    (h : ∀ c : L, q ∣ F.eval (Polynomial.C c)) (j : ℕ) : q ∣ F.coeff j := by
  by_cases h0 : F.coeff j = 0
  · rw [h0];exact dvd_zero _
  rw [IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
  intro x
  rw [Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
  exact coeff_contact F x _ (fun c => (Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j
abbrev specialize (P : Source2) (z : K) : Row 3 :=
  MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P
lemma atJet_eq (P : Source2) (z : K) (T : Polynomial L) :
    atJet (specialize P z) T = atL P z T := by
  change MvPolynomial.eval (jet T) (MvPolynomial.map _ P) = _
  rw [MvPolynomial.eval_map]
  have jets : jet T (n:=3) = ![T,T.derivative,hasse2 T] := by
    funext i
    fin_cases i <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
  rw [jets]
  rfl
lemma spread (k : ℕ) (hk : 2 ≤ k) (e : Fin 3 →₀ ℕ) :
    (∑ i ∈ e.support, (k-i.val)*e i) + jetOrder2 e = grade2 e * k := by
  change e.sum (fun i a => (k-i.val)*a) + _ = _
  rw [Finsupp.sum_fintype _ _ (by intro i; simp),Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,jetOrder2,grade2]
  have h1 := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have h2 := Nat.sub_add_cancel hk
  nlinarith [congrArg (fun x => x * e 1) h1,congrArg (fun x => x * e 2) h2]
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}
lemma degree_row (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (z : K) (e : Fin 3 →₀ ℕ) (he : e ∈ (specialize P z).support) :
    ((specialize P z).coeff e).natDegree + ∑ i ∈ e.support, (k-i.val)*e i ≤ W-1 := by
  rw [MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
  rw [specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
  set d0 := ((P.coeff e).map (evalSeedAt z)).natDegree
  have hnz : ((P.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr he
  rw [Polynomial.coeff_map] at hnz
  have hne : (P.coeff e).coeff d0 ≠ 0 := fun h => hnz (by rw [h, map_zero])
  have hmem_s : ((P.coeff e).coeff d0).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨s, hs⟩ := hmem_s
  have hel : triWeightedEligible D w t u A₀ A₁ k W e d0 s := by
    by_contra hnot; exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)

  have hb := hel.2.2
  have hs := spread k hk e
  omega
lemma loss_degree (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (z : K) {T U : Polynomial L} (hT : T.natDegree ≤ k)
    (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((line (specialize P z) T U).coeff j).natDegree < W + τ*j := by
  have hq := line_degree hk _ T U (W-1) (degree_row hP hk z) hT hU j
  omega
lemma mixed_amb (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (a b : ℕ) :
    mixed a b P ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
  have each (i : Fin 2) (m : ℕ) (Q : Source2)
      (hq : Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W) :
      (src i)^[m] Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
    induction m with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact sourceHasse2_mem_triWeightedAmbient _ _ ih
  exact each 1 b _ (each 0 a _ hP)
lemma mixed_phys {word : I → L} (hP : P ∈ physical2 word m) (a b : ℕ) :
    mixed a b P ∈ physical2 word m := by
  have each (i : Fin 2) (r : ℕ) (Q : Source2) (hq : Q ∈ physical2 word m) :
      (src i)^[r] Q ∈ physical2 word m := by
    induction r with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact mem_physical2_sourceHasse2 _ _ _ _ ih
  exact each 1 b _ (each 0 a _ hP)
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
theorem along (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    {H B : Polynomial L} (hH : H ≠ 0) (hB : B ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hPole : ∀ F, H ∣ F - liftPoly f → B ∣ atL P z F)
    (hsize : T + H.natDegree + 2 ≤ k + τ)
    (hcost : W + τ*m ≤ S*T + B.natDegree) :
    OrderAt (specialize P z) (liftPoly f) (m+1) := by
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  let F := line (specialize P z) (liftPoly f) U
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hA (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i)) ^ S ∣ F.coeff j := by
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hzero : R.eval (nodeL i) = 0 := locator_eval_zero nodeL A i hi
    simp only [Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
      smul_zero,add_zero]
    exact hhits i (hsub hi)
  have hpole : B ∣ F.coeff j := by
    apply coeff_dvd F hB
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply hPole
    rw [add_sub_cancel_left,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  change F.coeff j = 0
  by_contra hne
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hlt : (F.coeff j).natDegree < S*T + B.natDegree :=
    (loss_degree hP hk hW z hdeg hU j).trans_le
      ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
  obtain ⟨q,hq⟩ := hpole
  have hnq : q ≠ 0 := fun e => hne (by rw [hq,e,mul_zero])
  rw [hq,Polynomial.natDegree_mul hB hnq] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hnq
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot];exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
  · rw [hcardA];omega
end
end Koala7054.Contact
end
