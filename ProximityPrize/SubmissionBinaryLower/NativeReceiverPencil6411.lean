import ProximityPrize.SubmissionBinaryLower.ReceiverGenericDenominator6411
import ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
import ProximityPrize.SubmissionBinaryLower.ReceiverDerivativeFoundation6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411

private lemma q_injective (q:ℕ) (hq:q=1 ∨ q=2) : Function.Injective (fun z:K => z^q) := by
  rcases hq with rfl|rfl
  · intro z w h; simpa using h
  · exact frobenius_inj K 2

private theorem countHigh {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

/-- Construct the actual rational receiver simultaneously for any retained seed of this factor. -/
theorem receiver_at_seed {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z z₀ : K} {p p₀ : K[X]} {A A₀ : Finset I} (d₀ : NativeAt f z₀ p₀ A₀)
    (low : LowRepresentative d₀) (geom : B6407SmallGateOrdinary.Geometry f)
    (clean : MiddleStable f z₀) (mid : d₀.D.gj 1=0) (d : NativeAt f z p A) :
    ∃ b : K[X], C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative ∧
      (∀ i : I, 1≤d.D.k i → b.eval (BinaryIRSProfile.domain i)=
        (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) ∧
      4*b.natDegree≤3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree := by
  classical
  have m : d.D.gj 1=0 := by rw [d.middle_specialization,d₀.generic_middle_zero clean mid,Polynomial.map_zero]
  have cc : ((Finset.univ : Finset I).filter fun i=>2≤d.D.k i).card=d₀.D.n2+d₀.D.n3 := by
    rw [d.orders,←d₀.orders]
    unfold KerD45Data.n2 KerD45Data.n3
    exact countHigh _ _
  have plane := (native_representative_beta_gates d₀ low geom).2
  change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<447200 at plane
  have part := d₀.D.n_sum_eq_N
  change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
  have wf : d.D.W_F=d₀.D.W_F := d.weight.trans d₀.weight.symm
  have hmin := d.D.hWF_lo
  change 5242875≤d.D.W_F+1 at hmin
  have load : 2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
      4*((Finset.univ : Finset I).filter fun i=>2≤d.D.k i).card := by
    rw [cc]; change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_; omega
  obtain ⟨k,mh,kill⟩ := native_operator_zero d.D m load
  obtain ⟨κ,kd,krel⟩ := locator_operator_coefficient
  obtain ⟨md,μn,_⟩ := locator_structure
  have der : Ndom.derivative≠0 := by rw [md]; exact C_ne_zero.mpr μn
  have eq : k=κ := mul_right_cancel₀ der (mh.symm.trans krel)
  exact zero_middle_unshifted_receiver6411 d.D m k (by rw [eq]; exact kd) mh kill

/-- One reduced spatial denominator for all retained seeds, with its cube dividing each nonexceptional leading form. -/
theorem native_receiver_pencil_third6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)<S.card) :
    ∃ (recv : ↥S → K[X]) (d u v : L[X]) (E : Finset (↥S)), d≠0 ∧ 3*d.natDegree≤f.WF-5242874 ∧ E.card≤d.natDegree ∧
      (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
         (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
      (∀ z : ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
          d*(recv z).map jK) ∧
      (∀ z : ↥S,z∉E → d^3∣((native z.val z.property).D.gj 2).map jK) := by
  classical
  let make (z:↥S) := receiver_at_seed (native z₀ h₀) low geom clean mid (native z.val z.property)
  let recv (z:↥S) := (make z).choose
  have recid (z:↥S) : C (Ndom.coeff 1)*(recv z)^4 =
      (((native z.val z.property).D.gj 2)^3*(Ndom*(native z.val z.property).D.gj 0)).derivative :=
    (make z).choose_spec.1
  let t (z:K) := z^q
  let a (z:↥S) := (native z.val z.property).D.gj 2
  let c (z:↥S) := recv z
  let z0 : ↥S := ⟨z₀,h₀⟩
  let z1 : ↥S := ⟨z₁,h₁⟩
  let D := C (t z₁-t z₀)*a z0*a z1
  let U := C (t z₁)*c z0*a z1-C (t z₀)*c z1*a z0
  let V := c z1*a z0-c z0*a z1
  let am (z:↥S) := (a z).map jK
  let cm (z:↥S) := (c z).map jK
  let tm (z:↥S) := jK (t z.val)
  have ti : Function.Injective t := q_injective q hq
  have tmj : Function.Injective tm := by
    intro z w h
    exact Subtype.ext (ti ((jK).injective h))
  have neq : t z₁-t z₀≠0 := sub_ne_zero.mpr (fun h => sep (ti h).symm)
  have anz (z:↥S) : a z≠0 := (native z.val z.property).D.g2_ne_zero
  have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) : am z≠0 :=
    (Polynomial.map_ne_zero_iff (jK).injective).mpr (anz z)
  have bound0 (z:↥S) : (a z).natDegree≤f.WF-5242874 := by
    have h := (native z.val z.property).D.natDegree_gj_le 2
    change (a z).natDegree≤(native z.val z.property).D.W_F+1-5242875 at h
    rw [(native z.val z.property).weight] at h
    have exactSub (n:ℕ) : n+1-5242875=n-5242874 := by omega
    exact (exactSub f.WF) ▸ h
  have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) : (am z).natDegree≤f.WF-5242874 :=
    natDegree_map_le.trans (bound0 z)
  have dn : D≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr neq) (anz z0)) (anz z1)
  have size : (D.map jK).natDegree<(Finset.univ : Finset (↥S)).card := by
    have h := natDegree_mul_le (p:=C (t z₁-t z₀)*a z0) (q:=a z1)
    have h' := natDegree_C_mul_le (t z₁-t z₀) (a z0)
    have hb := bound0 z0
    have hc := bound0 z1
    rw [Finset.card_univ,Fintype.card_coe]
    apply lt_of_le_of_lt natDegree_map_le
    dsimp only [D]
    omega
  have ids (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) :
      (U.map jK+C (tm z)*V.map jK)*am z=D.map jK*cm z := by
    have quart := zero_middle_seed_secant6411 (native z₀ h₀) (native z₁ h₁) (native z.val z.property)
      low geom clean mid
    have four (x y : K) : (x-y)^4=x^4-y^4 := by
      simpa using sub_pow_char_pow x y 2
    have mu: Ndom.coeff 1≠0:=locator_structure.2.1
    have raw := receiver_secant (a z0) (a z1) (a z) _ _ _ _ _ _ Ndom
      (t z₁-t z.val) (t z.val-t z₀) (t z₀-t z₁) (Ndom.coeff 1) mu
      (recid z0) (recid z1) (recid z) (by simpa only [four,t] using quart)
    change C (t z₁-t z.val)*c z0*a z1*a z + C (t z.val-t z₀)*c z1*a z*a z0 +
      C (t z₀-t z₁)*c z*a z0*a z1=0 at raw
    simp only [map_sub] at raw
    have rr : (U+C (t z.val)*V)*a z=D*c z := by
      dsimp only [D,U,V]
      rw [map_sub]
      linear_combination raw
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,am,cm,tm] using
      congrArg (Polynomial.map jK) rr
  obtain ⟨d,u,v,E,dn',cap,_,exc,rep,good⟩ := seed_pencil_primitive_cap6411 Finset.univ tm tmj
    (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
    (f.WF-5242874) size am cm an bound ids
  have midata (z:↥S):C (jK (Ndom.coeff 1))*(cm z)^4 =
      ((am z)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative := by
    have hm := congrArg (fun p:K[X] => p.map jK) (recid z)
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, ←derivative_map] at hm
    exact hm
  have sq (z:↥S) (hz:z∉E):d^3∣am z :=
    coprime_den_cube (am z) (cm z) (u+C (tm z)*v) d _ _ (jK (Ndom.coeff 1))
      ((_root_.map_ne_zero jK).mpr locator_structure.2.1) (an z (Finset.mem_univ z)) (midata z)
      (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
      (rep z (Finset.mem_univ z))
  have live : ∃ z : ↥S,z∉E := by
    by_contra! dead
    have h : (Finset.univ:Finset (↥S))⊆E := fun z _ => dead z
    have cnt := Finset.card_le_card h
    rw [Finset.card_univ,Fintype.card_coe] at cnt
    omega
  obtain ⟨z,hz⟩ := live
  have boundSq := natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
  rw [natDegree_pow] at boundSq
  refine ⟨recv,d,u,v,E,dn',boundSq.trans (bound z (Finset.mem_univ z)),exc,?_,?_,sq⟩
  · intro label; exact (make label).choose_spec.2.1
  · intro label; exact rep label (Finset.mem_univ _)

#print axioms receiver_at_seed
#print axioms native_receiver_pencil_third6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
