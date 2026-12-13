import ProximityPrize.SubmissionBinaryLower.LowTangentJets6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedFibre6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
open B6407OffPlaneTangent B6407Prefix B6407NativeLabelAssembly
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X


open B6407Table4Common B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found
open B6407HybridP64 (linePow)

def CubicJetsStable {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  ∀ i : I, (seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0).eval z=0 →
    seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0=0

private theorem drop40 {J : Type} [Fintype J] (p : J→K[X]) (H : ℕ)
    (cap : ∀ j,(p j).natDegree≤H) :
    ∃ E : Finset K,E.card≤Fintype.card J*H ∧ ∀ z∉E,∀ j,(p j).eval z=0 → p j=0 := by
  classical
  let E := (Finset.univ : Finset J).biUnion fun ij => (p ij).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc
      E.card≤∑ ij : J,(p ij).roots.toFinset.card := Finset.card_biUnion_le
      _≤∑ _ij : J,H := Finset.sum_le_sum
        (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
      _=_ := by simp
  · intro z hz j root
    by_contra n
    apply hz
    apply Finset.mem_biUnion.mpr
    exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩


theorem stable_cubic_jets {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤1400000000*q ∧ ∀ z∉E,CubicJetsStable f z := by
  let p (i : I) := seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0
  have degree (i : I) : (p i).natDegree≤106*q :=
    seedJet_degree f.F _ _ q _ _ _ _ height ((B6407HybridP64.linePow_natDegree_le u₀ u₁ q) _)
  obtain ⟨E,loss,prop⟩ := drop40 p (106*q) degree
  refine ⟨E,loss.trans ?_,prop⟩
  rw [BinaryLargeGap.index_card,B6401Params.N]
  omega

noncomputable def degreeOne {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  (B6407LabelAlphabet.exceptions f).filter fun i =>
    seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0 = 0

theorem degreeOne_sub {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    degreeOne f ⊆ B6407LabelAlphabet.exceptions f := Finset.filter_subset _ _

noncomputable def nativeDegreeOne (D : KerD45Data) : ℕ :=
  (Finset.univ.filter fun i : I => D.k i=2 ∧
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ∧
    (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0).card

private theorem fibre_coeff (p : BiPoly K) (x y : K) (j : ℕ) :
    (((shiftBi x y p).coeff j).coeff 0)=(taylor y (p.map (evalRingHom x))).coeff j := by
  have hom : (evalRingHom (0:K)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro p
    simp [eval_comp]
  have eq : (shiftBi x y p).map (evalRingHom 0)=taylor y (p.map (evalRingHom x)) := by
    unfold shiftBi
    rw [Polynomial.map_comp,map_map,hom]
    simp [taylor_apply,add_comm]
  have h := congrArg (fun g : K[X] => g.coeff j) eq
  simpa only [coeff_map,Polynomial.coe_evalRingHom,coeff_zero_eq_eval_zero] using h

private theorem taylor_coeff_sum {R : Type*} [CommRing R] (p : R[X]) (x : R) (n k : ℕ)
    (d : p.natDegree<n) :
    (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)) := by
  nth_rw 1 [p.as_sum_range' n d]
  simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]


private theorem shifted_cubic40 (D : KerD45Data) (x y : K) :
    ((shiftBi x y D.f0).coeff 3).coeff 0=(D.gj 1).derivative.eval x := by
  rw [fibre_coeff,taylor_coeff_sum _ _ 6 _ (natDegree_map_le.trans_lt
    (D.f0_natDegree_le.trans_lt (by decide)))]
  have l := D.f0_coeff_odd 1
  change D.f0.coeff 3=(D.Bj 1).comp (X^2) at l
  have four : (4:K)=0 := by
    rw [show (4:K)=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
  have ten : (10:K)=0 := by
    rw [show (10:K)=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    show Nat.choose 0 3=0 by decide, show Nat.choose 1 3=0 by decide,
    show Nat.choose 2 3=0 by decide, show Nat.choose 3 3=1 by decide,
    show Nat.choose 4 3=4 by decide, show Nat.choose 5 3=10 by decide,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
    Nat.sub_self,pow_zero,mul_one,zero_add,add_zero,coeff_map,
    Polynomial.coe_evalRingHom,l,KerD45Data.gj,derivative_even_odd_char2]

theorem degreeOne_eq_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (clean : CubicJetsStable f z) :
    (degreeOne f).card = nativeDegreeOne d.D := by
  have hf : d.D.f0=evalZBiPoly (f.F.coeff 0) z := by
    rw [KerD45Data.f0,d.contact,evalZContact,coeff_map]
    rfl
  have test (i : I) :
      seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 0 3 0 = 0 ↔
      (d.D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0 := by
    rw [←shifted_cubic40 d.D _ ((linePow u₀ u₁ q i).eval z),hf,←seedJet_specialize]
    exact ⟨fun h => by rw [h,eval_zero],clean i⟩
  unfold degreeOne B6407LabelAlphabet.exceptions nativeDegreeOne
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre,test,and_assoc]

theorem degreeOne_tail {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (hi : i∈degreeOne f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 1 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^4*L := by
  obtain ⟨he,hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨two,bad⟩ := (Finset.mem_filter.mp he).2
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  let p := (localized x y f.fc).coeff 0
  have h0 : ordinateHom x y (f.F.coeff 1)=0 := by
    change taylor y (evalXAt (f.F.coeff 1) x)=0
    rw [show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
  have ep : p=g.map C := by
    unfold p g
    rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
  obtain ⟨L₀,deg₀,lc,form₀⟩ := B6407LabelFibre.tail_data f i bad
  rw [two] at deg₀ form₀
  change g=X^3*L₀ at form₀
  have h0c : L₀.coeff 0=0 := by
    unfold seedJet at hc
    rw [lineShift_coeff_zero] at hc
    change g.coeff 3=0 at hc
    rw [form₀,show (3:ℕ)=0+3 by decide] at hc
    simpa only [coeff_X_pow_mul] using hc
  let L := L₀.divX
  have hdiv : L₀=X*L := by
    simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
  have deg : L.natDegree≤1 := by
    rw [show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
    omega
  have form : g=X^4*L := by
    rw [form₀,hdiv,←mul_assoc,←pow_succ]
  have hn₀ : L₀≠0 := leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
  have hn : L≠0 := fun h => hn₀ (by rw [hdiv,h,mul_zero])
  have hs (b : ℕ) : (L.coeff b).natDegree≤H :=
    by
      rw [show L=L₀.divX from rfl,coeff_divX]
      apply B6407LabelFibre.tail_seed_cap f i height bad L₀
      rw [two]
      exact form₀
  refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
  · have support (a b j : ℕ) (nz : c3 (L.map C : Fibre K) a b j≠0) :
        a=0 ∧ b≤1 ∧ j≤H := by
      have az : a=0 := by
        by_contra n
        apply nz
        simp [c3,coeff_map,coeff_C,n]
      have e : (L.coeff b).coeff j≠0 := by
        simpa only [c3,coeff_map,coeff_C_zero,az] using nz
      have Cn : L.coeff b≠0 := fun z => e (by rw [z,coeff_zero])
      exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
    refine ⟨?_,?_,?_⟩
    · intro a b j nz
      simp [(support a b j nz).1]
    · intro a b j nz
      simpa using (support a b j nz).2.1
    · intro a b j nz
      simpa using (support a b j nz).2.2
  · change p=_
    rw [ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]


end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
