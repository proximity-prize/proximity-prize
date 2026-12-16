import ProximityPrize.SubmissionBinaryLower.GroupOfReceiverPoleCount6411
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

-- Source unit ReceiverExteriorCount6411.lean
section UnitOfReceiverExteriorCount6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407ZeroMiddle B6407P0Profile B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

private theorem mapsGCD (p q:K[X]) (x:L) (a:(p.map jK).eval x=0) (b:(q.map jK).eval x=0) :
    ((EuclideanDomain.gcd p q).map jK).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [a,b]

/-- The same exterior common roots are charged to both the locator and the resultant. -/
def ExteriorLoss6430 (D : KerD45Data) (r : ℕ) : Prop :=
  ∃ B : Finset L,
    B.card ≤ D.W_F-wY+1-fitLoad D ∧
    (denominator (D.gj 2)).natDegree ≤ r+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+B.card ∧
    ∀ x ∈ B, (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧
      ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0

theorem ExteriorLoss6430.weaken {D : KerD45Data} {r : ℕ} (h : ExteriorLoss6430 D r) :
    (denominator (D.gj 2)).natDegree ≤ r+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+(D.W_F-wY+1-fitLoad D) := by
  obtain ⟨_,budget,count,_⟩ := h
  omega

/-- All but the explicit domain and fit slack charges of the native logarithmic denominator
give distinct exterior odd poles, each with nonzero free slope constant. -/
theorem odd_exterior_supply6411 (D : KerD45Data) (mid : D.gj 1=0) :
    ∃ E : Finset L,
      ExteriorLoss6430 D E.card ∧
      ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
          (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 := by
  classical
  let a := (D.gj 2).map jK
  let c := (D.gj 0).map jK
  let U := a.roots.toFinset
  let O := U.filter fun x => a.rootMultiplicity x%2=1
  let node : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
  let dom := (Finset.univ:Finset I).map node
  let Good := (O \ dom).filter fun x => c.eval x≠0
  let Bad := (O \ dom).filter fun x => c.eval x=0
  let Occ := Finset.univ.filter fun i : I => (D.gj 2).eval (BinaryIRSProfile.domain i)=0
  let Sites₂ := Finset.univ.filter fun i:I=>D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
  let Sites₀ := Finset.univ.filter fun i:I=>D.k i=0
  let Sites₃ := Finset.univ.filter fun i:I=>3≤ D.k i
  have an : a≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
  have oCard : (denominator (D.gj 2)).natDegree=O.card := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero U (Finset.Subset.refl _)
    have e (x:L) : a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0) := by split_ifs <;> omega
    change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
    rw [h]
    calc
      _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0 := Finset.sum_congr rfl (fun x _ => e x)
      _ = _ := by rw [←Finset.sum_filter]; simp [O]
  have away (x:L) (hx:x∉dom) (i:I) : jK (BinaryIRSProfile.domain i)≠x :=
    fun eq => hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have badPrice : Bad.card ≤ D.W_F-wY+1-fitLoad D := by
    apply exterior_content_card_le
    · intro x hx; exact away _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    · intro x hx
      obtain ⟨mm,cx⟩ := Finset.mem_filter.mp hx
      have hO := Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
      have ax : a.eval x=0 := (rootMultiplicity_pos an).mp (by omega)
      apply mapsGCD _ _ _ ax
      apply mapsGCD _ _ _ _ cx
      simp [mid]
  have occBound : Occ.card≤ D.n0+(nativeFiniteOneSites D).card+B6407H16Total.nativeExceptional D+D.n3 := by
    have ineq : Occ⊆Sites₀∪nativeFiniteOneSites D∪Sites₂∪Sites₃ := by
      intro i hi
      have az := (Finset.mem_filter.mp hi).2
      by_cases k0 : D.k i=0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
      by_cases k3 : 3≤ D.k i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
      have fibre : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 :=
        (slope_fibre_zero_iff_of_positive i (by omega) (by omega)).mpr ⟨az,by simp [mid]⟩
      by_cases k1 : D.k i=1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,fibre⟩)))
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,fibre⟩))
    have h₀ := Finset.card_le_card ineq
    have h₁ := Finset.card_union_le (Sites₀∪nativeFiniteOneSites D∪Sites₂) Sites₃
    have h₂ := Finset.card_union_le (Sites₀∪nativeFiniteOneSites D) Sites₂
    have h₃ := Finset.card_union_le Sites₀ (nativeFiniteOneSites D)
    have e₀ : D.n0=Sites₀.card := by unfold KerD45Data.n0; congr 1
    have e₂ : B6407H16Total.nativeExceptional D=Sites₂.card := by unfold B6407H16Total.nativeExceptional; congr 1
    have e₃ : D.n3=Sites₃.card := by unfold KerD45Data.n3; congr 1
    rw [e₀,e₂,e₃]
    omega
  have cov : O⊆Good∪Bad∪Occ.map node := by
    intro x hx
    by_cases inside : x∈dom
    · obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp inside
      have odd := (Finset.mem_filter.mp hx).2
      have root : (a.eval (node i))=0 := (rootMultiplicity_pos an).mp (by omega)
      change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
      rw [eval_map_apply] at root
      have az : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := (jK).injective (by simpa using root)
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,az⟩,rfl⟩)
    · have ff := Finset.mem_sdiff.mpr ⟨hx,inside⟩
      by_cases cc : c.eval x=0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
  have n := Finset.card_le_card cov
  have h := Finset.card_union_le (Good∪Bad) (Occ.map node)
  rw [Finset.card_map] at h
  have h' := Finset.card_union_le Good Bad
  refine ⟨Good,⟨Bad,badPrice,by omega,?_⟩,?_⟩
  · intro x hx
    obtain ⟨mm,cx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ho,hd⟩ := Finset.mem_sdiff.mp mm
    have odd := (Finset.mem_filter.mp ho).2
    exact ⟨away x hd,(rootMultiplicity_pos an).mp (by omega),cx⟩
  intro x hx
  obtain ⟨hh,hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨ho,hd⟩ := Finset.mem_sdiff.mp hh
  exact ⟨(Finset.mem_filter.mp ho).2,away x hd,hc⟩

#print axioms odd_exterior_supply6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverExteriorCount6411

-- Source unit NativeReceiverPencilFull6411.lean
section UnitOfNativeReceiverPencilFull6411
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
    (T.filter fun i => 2≤ k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤ k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤ k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

/-- One reduced spatial denominator for all retained seeds, with its cube dividing each nonexceptional leading form. -/
theorem native_receiver_pencil_full6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)< S.card) :
    ∃ (recv : ↥S → K[X]) (d u v : L[X]) (E : Finset (↥S)), d≠0 ∧ 3*d.natDegree≤ f.WF-5242874 ∧ E.card≤ d.natDegree ∧
      (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
         (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
      (∀ z : ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
          d*(recv z).map jK) ∧
      (∀ z : ↥S, C (jK (Ndom.coeff 1))*((recv z).map jK)^4 =
          ((((native z.val z.property).D.gj 2).map jK)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative) ∧
      (∀ z : ↥S,z∉E → IsCoprime d (u+C (jK (z.val^q))*v)) ∧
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
  have bound0 (z:↥S) : (a z).natDegree≤ f.WF-5242874 := by
    have h := (native z.val z.property).D.natDegree_gj_le 2
    change (a z).natDegree≤(native z.val z.property).D.W_F+1-5242875 at h
    rw [(native z.val z.property).weight] at h
    have exactSub (n:ℕ) : n+1-5242875=n-5242874 := by omega
    exact (exactSub f.WF) ▸ h
  have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) : (am z).natDegree≤ f.WF-5242874 :=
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
  refine ⟨recv,d,u,v,E,dn',boundSq.trans (bound z (Finset.mem_univ z)),exc,?_,?_,midata,(fun z nz => (good z (Finset.mem_univ _) nz).1),sq⟩
  · intro label; exact (make label).choose_spec.2.1
  · intro label; exact rep label (Finset.mem_univ _)

#print axioms receiver_at_seed
#print axioms native_receiver_pencil_full6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeReceiverPencilFull6411

-- Source unit ReceiverExteriorPersist6411.lean
section UnitOfReceiverExteriorPersist6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L : Type*} [Field L] [CharP L 2]

private lemma mul_orders (x:L) (p:L[X]) (pn:p≠0) (k:ℕ) :
    (p^k).rootMultiplicity x=k*p.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]

private theorem order_derivative (x:L) (p:L[X]) (dn:p.derivative≠0) :
    p.rootMultiplicity x≤ p.derivative.rootMultiplicity x+1 := by
  have pn : p≠0 := fun eq => dn (by simp [eq])
  by_cases h : p.rootMultiplicity x%2=1
  · have d := (derivative_local_orders x p pn).1 h; omega
  · have d := (derivative_local_orders x p pn).2 (by omega)
    have e := (le_rootMultiplicity_iff dn).mpr d
    omega

/-- At a root of the fixed denominator, a label with no cancellation has a prescribed lower
valuation even when the free native coefficient vanishes. -/
theorem generic_pole_order6411 (a c N b d u : L[X]) (μ x : L) (hn : μ≠0)
    (an : a≠0) (dn : d≠0) (dx : d.eval x=0) (cop : IsCoprime d u)
    (der : C μ*b^4=(a^3*(N*c)).derivative) (rep : u*a=d*b) :
    4*d.rootMultiplicity x ≤ a.rootMultiplicity x+1 := by
  have ux : u.eval x≠0 := by
    intro v
    obtain ⟨r,s,h⟩:=cop
    have e := congrArg (eval x) h
    simp only [eval_add,eval_mul,eval_one,dx,v,mul_zero,zero_add] at e
    exact zero_ne_one e
  have un:u≠0:=fun z => ux (by simp [z])
  have bn:b≠0:=by
    intro z
    apply mul_ne_zero un an
    rw [rep,z,mul_zero]
  have cd : C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)
  have Qd : (a^3*(N*c)).derivative≠0 := der ▸ cd
  have Qn : a^3*(N*c)≠0 := fun hz => Qd (by rw [hz,derivative_zero])
  have dh := order_derivative x _ Qd
  have e := congrArg (Polynomial.rootMultiplicity x) der
  rw [rootMultiplicity_mul cd,rootMultiplicity_C,zero_add,mul_orders _ _ bn] at e
  rw [rootMultiplicity_mul Qn,mul_orders _ _ an] at dh
  have re := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_eq_zero ux,zero_add,
    rootMultiplicity_mul (mul_ne_zero dn bn)] at re
  omega

/-- A single exterior anchor with odd order forces the same multiplicity lower bound at
every cancellation-free label, independent of any zeros of the ordinate there. -/
theorem anchor_pole_persists6411 (a c N b d u a' c' b' u' : L[X]) (μ x : L)
    (hn : μ≠0) (an : a≠0) (dn : d≠0) (hx : N.eval x≠0) (cx : c.eval x≠0)
    (odd : a.rootMultiplicity x%2=1) (der : C μ*b^4=(a^3*(N*c)).derivative)
    (rep : u*a=d*b) (an' : a'≠0) (cop : IsCoprime d u')
    (der' : C μ*b'^4=(a'^3*(N*c')).derivative) (rep' : u'*a'=d*b') :
    (X-C x)^a.rootMultiplicity x ∣ a' := by
  obtain ⟨dx,eq⟩ := receiver_odd_exterior_pole a c N b d u μ x hn an dn hx cx odd der rep
  have bo : b≠0:=by
    intro bz
    rw [bz,rootMultiplicity_zero] at eq
    omega
  have un : u≠0 := by
    intro uz
    rw [uz,zero_mul] at rep
    exact mul_ne_zero dn bo rep.symm
  have eq' := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bo)] at eq'
  have p := generic_pole_order6411 a' c' N b' d u' μ x hn an' dn dx cop der' rep'
  apply (le_rootMultiplicity_iff an').mp
  omega

#print axioms generic_pole_order6411
#print axioms anchor_pole_persists6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverExteriorPersist6411

-- Source unit ReceiverNativeOddPole6411.lean
section UnitOfReceiverNativeOddPole6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open B6407GradedShear
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]

/-- With the seed left formal, the leading form, its spatial derivative, and the graded shear
denominator all vanish at an exterior anchor. This applies to every seed by specialization. -/
theorem native_odd_fixed_jet6411 (ι:F→+*L) (a d:F[X][X]) (red:IsReduced a d)
    (G:Finset F) (short:∀ i:ℕ,(a.coeff i).natDegree< G.card) (z:F) (x:L)
    (an:((a.map (evalRingHom z)).map ι)≠0)
    (m:ℕ) (em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
    (odd:m%2=1) (en:2 ≤ m)
    (free:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι) :
    ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
    ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
    ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0 := by
  let j:=Polynomial.mapRingHom ι
  let y : L[X]:=C x
  let t : L[X][X] := X-C y
  have cdiv := generic_divisor_interpolate6411 ι a ((X-C x)^m) G short free
  have ex : t^m∣a.map j := by simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using cdiv
  obtain ⟨r,ar⟩:=ex
  have sp : (a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
  have rx : r.eval y≠0 := by
    intro nz
    have dv := dvd_iff_isRoot.mpr nz
    change t∣r at dv
    have gr : t^(m+1)∣a.map j := by obtain ⟨u,ur⟩:=dv; exact ⟨u,by rw [ar,ur,pow_succ];ring⟩
    have gr' := _root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
    have gsp : (X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι := by
      rw [←sp]
      simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using gr'
    have e := (le_rootMultiplicity_iff an).mpr gsp
    omega
  obtain ⟨g,_,ag,ad⟩:=red.2.2
  have rel : d*a.derivative=d.derivative*a := by rw [ad,ag]; ring
  have mapped := congrArg (Polynomial.map j) rel
  simp only [Polynomial.map_mul,←derivative_map] at mapped
  have e : (d.map j).eval y=0 := log_relation_at_odd6411 (a.map j) (d.map j) r y m odd ar rx mapped
  have ty : t.eval y=0:=by simp [t]
  have dt : t.derivative=1:=by simp [t,derivative_sub]
  have az : (a.map j).eval y=0 := by rw [ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
  refine ⟨az,?_,e⟩
  change (a.derivative.map j).eval y=0
  rw [←derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
    eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]

#print axioms native_odd_fixed_jet6411
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end UnitOfReceiverNativeOddPole6411

-- Source unit ReceiverNativeChart6411.lean
section UnitOfReceiverNativeChart6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]

noncomputable def exteriorChart6411 (e:K→+*L) (x:L) : K[X][X]→+*L[X][X] :=
    (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))

private theorem chart_zero (e:K→+*L) (x:L) (p:K[X][X]) :
    (exteriorChart6411 e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 0=_
  rw [taylor_coeff_zero,Polynomial.coe_mapRingHom]

private theorem slope_odd_coeffs (F:ContactPoly (Polynomial K)) (lin:F.natDegree ≤ 1)
    (inv:contactDeriv F=0) : (F.coeff 1).coeff 1=0 ∧ (F.coeff 1).coeff 3=0 := by
  have d := (contact_coefficients F lin inv).1
  have eq0 := congrArg (fun p:BiPoly (Polynomial K) => p.coeff 0) d
  have eq2 := congrArg (fun p:BiPoly (Polynomial K) => p.coeff 2) d
  simp only [coeff_derivative,coeff_zero] at eq0 eq2
  have three : (3:K[X][X])=1 := by
    have z : (2:K[X][X])=0:=CharTwo.two_eq_zero
    linear_combination z
  constructor
  · simpa using eq0
  · have cast : ((2:ℕ):K[X][X])+1=1 := by rw [Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
    rw [cast,mul_one] at eq2
    exact eq2

theorem mapped_source_exterior_high6411 (e:K→+*L) (x:L) (F:ContactPoly (Polynomial K))
    (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
    (lin:F.natDegree ≤ 1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree ≤ 5)
    (f1:(F.coeff 1).natDegree ≤ 4) (mid:(F.coeff 1).coeff 2=0)
    (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
         (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
         (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
    (w W s q T J:ℕ) (hw:1< w) (u:Global K w W s q T)
    (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap (resultant (F.map (Polynomial.mapRingHom (exteriorChart6411 e x)))
      ((source q T u).map (Polynomial.mapRingHom (exteriorChart6411 e x))) 1 s) (J+3*s) := by
  let φ := exteriorChart6411 e x
  let f:=F.map (Polynomial.mapRingHom φ)
  have Fcoef (k n:ℕ) : ((f.coeff k).coeff n).coeff 0=
      ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f,coeff_map,Polynomial.coe_mapRingHom,φ,chart_zero]
  have ma := natDegree_map_le (p:=F.coeff 0) (f:=φ)
  have mb := natDegree_map_le (p:=F.coeff 1) (f:=φ)
  have top (k:ℕ): (f.coeff k).natDegree ≤ (F.coeff k).natDegree := by
    change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree ≤ _
    simp only [coeff_map,Polynomial.coe_mapRingHom]
    exact natDegree_map_le
  obtain ⟨one,three⟩ := slope_odd_coeffs F lin inv
  have fa (j:ℕ) (small:4< j) : ((f.coeff 0).coeff j).coeff 0=0 := by
    by_cases h:5< j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)),coeff_zero]
    · have z:j=5:=by omega
      rw [z,Fcoef,contact_leading F lin inv]
      exact van.2.1
  have fb (j:ℕ) (small:0< j) : ((f.coeff 1).coeff j).coeff 0=0 := by
    by_cases h:4< j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)),coeff_zero]
    · rw [Fcoef]
      have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4:=by omega
      rcases cases with rfl|rfl|rfl|rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.1
  obtain ⟨A,B,E⟩:=native_jet_inputs (f.coeff 0) (f.coeff 1) (φ d) (φ d.derivative)
    ((top 0).trans f0) ((top 1).trans f1) ((chart_zero e x d).trans van.2.2) fa fb
  obtain ⟨ci,cs,cw,ct⟩:=source_bounds (show 0< w by omega) u
  obtain ⟨v,ve⟩:=gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
  have bound := native_graded_jet_cap6411 φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) A B E
  rw [ve] at bound
  exact bound

theorem source_exterior_high6411 (e:K→+*L) (x:L) (F:ContactPoly (Polynomial K))
    (d:K[X][X]) (red:IsReduced ((F.coeff 1).coeff 4) d)
    (lin:F.natDegree ≤ 1) (inv:contactDeriv F=0) (f0:(F.coeff 0).natDegree ≤ 5)
    (f1:(F.coeff 1).natDegree ≤ 4) (mid:(F.coeff 1).coeff 2=0)
    (van:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 ∧
         (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 ∧
         (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
    (w W s q T J:ℕ) (hw:1< w) (u:Global K w W s q T)
    (cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J+3*s) := by
  have h:=mapped_source_exterior_high6411 e x F d red lin inv f0 f1 mid van w W s q T J hw u cap
  have eq:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
  exact (congrArg (fun p : L[X][X][X] => JetCap p (J+3*s)) eq).mp h

#print axioms mapped_source_exterior_high6411
#print axioms source_exterior_high6411
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end UnitOfReceiverNativeChart6411

-- Source unit ExteriorDescent6411.lean
section UnitOfExteriorDescent6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K L : Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X

noncomputable def liftExterior6411 (e : K→+*L) :
    BiPoly (Polynomial K) →+* BiPoly (Polynomial L) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))

theorem exterior_divisor_descends6411 (e : K→+*L) (rho : K[X]) (hr : rho.Monic)
    (roots : Finset L) (split : rho.map e=∏ a∈roots,(X-C a)) (b : ℕ)
    (Q : BiPoly (Polynomial K))
    (div : ∀ a∈roots,fibre a^(2*b)∣liftExterior6411 e Q) :
    spatialEmbed6411 (rho^(2*b)) ∣ Q := by
  classical
  let χ : K[X]→+*L[X] := Polynomial.mapRingHom e
  have comm : χ.comp C = C.comp e := by ext u; simp [χ]
  have pp : spatialEmbed6411 ((rho.map e)^(2*b))=locator (Function.Embedding.refl L) roots b := by
    rw [split,←Finset.prod_pow]
    simp [spatialEmbed6411,locator,fibre]
  have mapped : spatialEmbed6411 ((rho.map e)^(2*b)) ∣ liftExterior6411 e Q := by
    rw [pp]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ h
      have hu : IsUnit (i-j) := (sub_ne_zero.mpr h).isUnit
      have huu : IsUnit (C i-C j) := by rw [←map_sub]; exact hu.map C
      exact ((isCoprime_X_sub_C_of_isUnit_sub huu).map C).pow
    · exact div
  change C (((rho.map e)^(2*b)).map C) ∣ Q.map (Polynomial.mapRingHom χ) at mapped
  change C ((rho^(2*b)).map C) ∣ Q
  rw [C_dvd_iff_dvd_coeff] at mapped ⊢
  intro j
  apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((hr.pow _).map C)).mp
  have h := mapped j
  rw [coeff_map] at h
  have e1 : (((rho^(2*b)).map C).map χ) = (((rho.map e)^(2*b)).map C) := by
    rw [Polynomial.map_map,comm,←Polynomial.map_map,Polynomial.map_pow]
  rw [e1]
  exact h

#print axioms exterior_divisor_descends6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfExteriorDescent6411

-- Source unit ExteriorTestsToLocator6411.lean
section UnitOfExteriorTestsToLocator6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
open B6402SeedCoordinates B6402PrimarySystem P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]

theorem exterior_shift_seed6411 (e : K→+*L) (p : Polynomial (Polynomial K))
    (x : L) (n l : ℕ) :
    (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
      (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,map_add,coeff_add,hp,hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,Polynomial.map_add,coeff_add,ha,hb]
    | monomial i c =>
      simp only [Polynomial.map_monomial,
        Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
        taylor_coeff,hasseDeriv_monomial,eval_monomial]
      by_cases h : i=l
      · subst l
        simp only [ite_true,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
        simp only [coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
      · simp only [h,Ne.symm h,ite_false,←C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
        simp only [coe_mapRingHom,map_monomial,←C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]

theorem exterior_shift_coord6411 (e : K→+*L) (Q : BiPoly (Polynomial K))
    (x : L) (j n l : ℕ) :
    ((((lineShiftHom x 0 (liftExterior6411 e Q)).coeff j).coeff n).coeff l) =
      (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n := by
  simpa [lineShiftHom,liftExterior6411,taylor_apply,coeff_map] using
    exterior_shift_seed6411 e (Q.coeff j) x n l

private theorem exterior_swap_coeff6411 {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

theorem exteriorTests_low6411 {w W s q T H : ℕ}
    (e : K→+*L) (F : ContactPoly (Polynomial K)) (rho : K[X]) (hr : rho.Monic)
    (b J : ℕ) (u : Global K w W s q T) (hw : 0< w) (height : B6402MixedDegree.mixed q F≤ H)
    (hu : exteriorTests6411 F rho b J (T+s*H) u=0) {x : L} (hx : (rho.map e).eval x=0)
    {h j : ℕ} (hh : h< b) (hj : j≤ J+3*s+4*h) :
    ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0 := by
  ext l
  rw [coeff_zero,exterior_shift_coord6411]
  by_cases good : l≤ T+s*H
  · exact exteriorTests_root6411 e F rho hr b J (T+s*H) u hu hh hj good hx
  · have hz : (Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0 := by
      ext a
      rw [coeff_zero,exterior_swap_coeff6411]
      by_contra ne
      have z := B6402RegularSystem.resultant_weight F (source q T u) q H T s height
        (source_bounds hw u).2.2.2 a j l ne
      simp only [zero_mul,zero_add,one_mul] at z
      omega
    rw [hz,Polynomial.map_zero,map_zero,coeff_zero]

#print axioms exteriorTests_low6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfExteriorTestsToLocator6411

-- Source unit ReceiverExteriorRho6411.lean
section UnitOfReceiverExteriorRho6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6407ScaledShearPullback B6407ExteriorNative B6407ZeroMiddle B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- A monic base-field polynomial representing precisely the selected odd roots of a,
with all roots of b removed. Its roots remain simple over the algebraic closure. -/
theorem native_odd_root_polynomial6411 (a b:K[X]) (an:a≠0) :
    ∃ ρ:K[X], ρ.Monic ∧ (∀ x:L,((ρ.map jK).rootMultiplicity x ≤ 1)) ∧
    (∀ x:L,(ρ.map jK).eval x=0 ↔ (a.map jK).rootMultiplicity x%2=1 ∧ (b.map jK).eval x≠0) := by
  classical
  let t:=denominator a
  let g:=EuclideanDomain.gcd t b
  have tn : t≠0:=(denominator_nonzero_and_relation a an).1
  have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _
  have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨r,tr⟩:=gd
  have gn:g≠0:=fun z => tn (by simp [tr,z])
  have rn:r≠0:=fun z => tn (by simp [tr,z])
  let c := r.leadingCoeff⁻¹
  have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr rn)
  let ρ := C c*r
  have mon : ρ.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr rn))
  have jn (p:K[X]) (n:p≠0) : p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
  have ord (x:L) : (g.map jK).rootMultiplicity x + (r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2 := by
    have e:=congrArg (fun v:K[X] => (v.map jK).rootMultiplicity x) tr
    simp only [Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (jn g gn) (jn r rn))] at e
    exact e.symm.trans (reduced_leading_root_order jK a an x)
  have cc : (jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
  have ordr (x:L) : (ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x := by
    simp only [ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (jn r rn)),
      rootMultiplicity_C,zero_add]
  refine ⟨ρ,mon,(fun x => by rw [ordr];have p:=ord x;omega),?_⟩
  intro x
  change (ρ.map jK).IsRoot x ↔ _
  rw [←rootMultiplicity_pos (jn ρ mon.ne_zero),ordr]
  have eq:=ord x
  constructor
  · intro rpos
    have gr : (g.map jK).eval x≠0 := fun z => by have q:=(rootMultiplicity_pos (jn g gn)).mpr z;omega
    have rt : (t.map jK).eval x=0 := by
      rw [tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (jn r rn)).mp rpos,mul_zero]
    refine ⟨by omega,?_⟩
    intro bx
    apply gr
    dsimp only [g]
    rw [EuclideanDomain.gcd_eq_gcd_ab]
    simp [rt,bx]
  · rintro ⟨h,bx⟩
    have gx : (g.map jK).eval x≠0 := by
      intro z
      obtain ⟨l,v⟩:=gb
      apply bx
      rw [v,Polynomial.map_mul,eval_mul,z,zero_mul]
    rw [rootMultiplicity_eq_zero gx] at eq
    omega

private theorem deg_simple_of_subset {F:Type*} [Field F] [IsAlgClosed F] (r a:F[X])
    (rn:r≠0) (an:a≠0) (simple:∀ x:F,r.rootMultiplicity x ≤ 1)
    (imp:∀ x:F,r.eval x=0 → a.eval x=0) : r.natDegree ≤ a.natDegree := by
  classical
  let R:=r.roots.toFinset
  let A:=a.roots.toFinset
  have sub:R⊆A:=by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx))))
  have low:=sum_multiplicities_eq_degree r R (Finset.Subset.refl R)
  have hj : ∑ x∈R,r.rootMultiplicity x ≤ ∑ x∈R,a.rootMultiplicity x := by
    apply Finset.sum_le_sum
    intro x hx
    have e:= (rootMultiplicity_pos an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx)))
    exact (simple x).trans e
  have all:=sum_multiplicities_eq_degree a A (Finset.Subset.refl A)
  have compare : ∑ x∈R,a.rootMultiplicity x ≤ ∑ x∈A,a.rootMultiplicity x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
  omega

/-- Complete external-root rank supply in units of base-field coefficients. -/
theorem native_exterior_rho6411 (D:KerD45Data) (mid:D.gj 1=0) :
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧ (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      ExteriorLoss6430 D ρ.natDegree ∧
      ∀ x:L,(ρ.map jK).eval x=0 → ((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 := by
  classical
  obtain ⟨E,count,each⟩:=odd_exterior_supply6411 D mid
  obtain ⟨ρ,mon,simple,eq⟩:=native_odd_root_polynomial6411 (D.gj 2) (Ndom*D.gj 0) D.g2_ne_zero
  have rn : ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  have an := (Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
  have bound : ρ.natDegree ≤ (D.gj 2).natDegree := by
    have bd:=deg_simple_of_subset (ρ.map jK) ((D.gj 2).map jK) rn an simple (by
      intro x hx
      have o:=((eq x).mp hx).1
      exact (rootMultiplicity_pos an).mp (by omega))
    simpa only [natDegree_map] using bd
  have sub : E⊆(ρ.map jK).roots.toFinset := by
    intro x hx
    obtain ⟨o,far,c⟩:=each x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots rn).mpr
    apply (eq x).mpr
    refine ⟨o,?_⟩
    rw [Polynomial.map_mul,eval_mul]
    apply mul_ne_zero _ c
    unfold Ndom
    rw [Polynomial.map_prod,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (Ne.symm (far i))
  have le:= (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [natDegree_map] at le
  obtain ⟨B,budget,tax,common⟩ := count
  refine ⟨ρ,mon,bound,simple,⟨B,budget,by omega,common⟩,?_⟩
  intro x hx
  obtain ⟨o,n⟩:=(eq x).mp hx
  rw [Polynomial.map_mul,eval_mul] at n
  refine ⟨o,?_,right_ne_zero_of_mul n⟩
  rintro i rfl
  have e := B6407ExteriorNative.locator_root i
  apply left_ne_zero_of_mul n
  rw [eval_map_apply,e,map_zero]

#print axioms native_odd_root_polynomial6411
#print axioms native_exterior_rho6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverExteriorRho6411

-- Source unit ReceiverNativeExteriorFamily6411.lean
section UnitOfReceiverNativeExteriorFamily6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6401ListAndMCA (evalZBiPoly)
open B6401ContactKerD B6401QuotInterp B6407GradedShear B6407ScaledShearPullback B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

theorem spatial_eval_seed6411 (p:K[X][X]) (z:K) (x:L) :
    ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
    ((p.map (evalRingHom z)).map jK).eval x := by
  have sp : (p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
      (p.map (evalRingHom z)).map jK := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
  rw [←sp]
  have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
  simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm

theorem NativeAt.constant_specialization6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z:K} {p:K[X]} {A:Finset I} (h:NativeAt f z p A) :
    h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z) := by
  have ev:h.D.f1.coeff 0=h.D.gj 0 := by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.f1_coeff_even 0
  have eq : h.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←h.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←ev,eq]
  simp only [evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

/-- One actual anchor supplies a base-field polynomial with uniformly fixed leading, generic
shear and free-slope chart data at its roots. -/
theorem native_exterior_family6430 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)< S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card)
    (d : K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) :
    let D:=(native z₀ h₀).D
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧
      (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      ExteriorLoss6430 D ρ.natDegree ∧
      ∀ x:L,(ρ.map jK).eval x=0 →
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (d.map (Polynomial.mapRingHom jK)).eval (C x)=0 := by
  classical
  let n₀:=native z₀ h₀
  let a:=(f.F.coeff 1).coeff 4
  obtain ⟨ρ,mon,bounded,simple,count,good⟩:=native_exterior_rho6411 n₀.D mid
  obtain ⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,cop,_⟩ :=
    native_receiver_pencil_full6411 hq S P Az native h₀ h₁ sep low geom clean mid large
  let z0 : ↥S := ⟨z₀,h₀⟩
  let G : Finset K := ((Finset.univ : Finset (↥S)) \ E).image Subtype.val
  have gcard:G.card=S.card-E.card := by
    rw [show G = ((Finset.univ : Finset (↥S)) \ E).image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_coe]
  have room : mixed q f.F< G.card:=by rw [gcard];omega
  have μn : jK (Ndom.coeff 1)≠0 := (_root_.map_ne_zero jK).mpr locator_structure.2.1
  have anz (z:↥S) : ((native z.val z.property).D.gj 2).map jK≠0 :=
    (Polynomial.map_ne_zero_iff (jK).injective).mpr (native z.val z.property).D.g2_ne_zero
  refine ⟨ρ,mon,bounded,simple,count,?_⟩
  intro x hx
  obtain ⟨odd,away,cx⟩:=good x hx
  have nx : (Ndom.map jK).eval x≠0:= map_locator_at x away
  let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
  have two : 2 ≤ m:=by
    have key := (receiver_odd_exterior_pole _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd (der z0) (rep z0)).2
    change 4*_+1=3*m at key
    omega
  have fixed (z':K) (hz:z'∈G) : (X-C x)^m∣(a.map (evalRingHom z')).map jK := by
    obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz
    subst z'
    have hh: s∉E:=(Finset.mem_sdiff.mp hs).2
    dsimp only [a]
    rw [←(native s.val s.property).leading_specialization]
    exact anchor_pole_persists6411 _ _ _ _ _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd
      (der z0) (rep z0) (anz s) (cop s hh) (der s) (rep s)
  have spec : n₀.D.gj 2=a.map (evalRingHom z₀):=n₀.leading_specialization
  have em : ((a.map (evalRingHom z₀)).map jK).rootMultiplicity x=m:=by rw [←spec]
  have un : ((a.map (evalRingHom z₀)).map jK)≠0:=by rw [←spec];exact anz z0
  have van:=native_odd_fixed_jet6411 jK a d red G (fun i=>(coefficient_mixed_height f.F q _ 1 4 i le_rfl).trans_lt room)
    z₀ x un m em odd two fixed
  have nz : ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 := by
    intro z
    have eq:=spatial_eval_seed6411 ((f.F.coeff 1).coeff 0) z₀ x
    rw [z,eval_zero,←NativeAt.constant_specialization6411 n₀] at eq
    exact cx eq.symm
  exact ⟨away,cx,nz,van⟩

theorem native_exterior_family6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)< S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card)
    (d : K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) :
    let D:=(native z₀ h₀).D
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧
      (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      (denominator (D.gj 2)).natDegree ≤ ρ.natDegree+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+(D.W_F-wY+1-B6407P0Profile.fitLoad D) ∧
      ∀ x:L,(ρ.map jK).eval x=0 →
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (d.map (Polynomial.mapRingHom jK)).eval (C x)=0 := by
  obtain ⟨ρ,mon,bounded,simple,count,good⟩ :=
    native_exterior_family6430 hq S P Az native h₀ h₁ sep low geom clean mid large many d red
  exact ⟨ρ,mon,bounded,simple,count.weaken,good⟩

#print axioms native_exterior_family6430
#print axioms native_exterior_family6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverNativeExteriorFamily6411

-- Source unit ReceiverNativeUnits6411.lean
section UnitOfReceiverNativeUnits6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401ListAndMCA B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407NativeLabelAssembly B6407ZeroMiddle B6407GradedShear B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

/-- At each exterior root, at most H seeds lose the native constant. The exceptional set for
the whole monic base-field locator has cardinality at most H·deg(rho). -/
theorem native_exterior_units6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I) (native:∀ z∈S,NativeAt f z (P z) (Az z))
    (z₀:K) {p₀:K[X]} {A₀:Finset I} (base:NativeAt f z₀ p₀ A₀)
    (mid:(f.F.coeff 1).coeff 2=0)
    (r:K[X]) (mon:r.Monic)
    (roots:∀ x:L,(r.map jK).eval x=0 → ((base.D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0) :
    ∃ bad:Finset K,bad.card ≤ r.natDegree*mixed q f.F ∧
      ∀ z∈S,z∉bad → IsCoprime r (((evalZContact f.F z).coeff 1).eval (P z)) := by
  classical
  let c := (f.F.coeff 1).coeff 0
  let a := (f.F.coeff 1).coeff 4
  let E := (r.map jK).roots.toFinset
  let zeroSeeds (x:L) := S.filter fun z => ((c.map (evalRingHom z)).map jK).eval x=0
  have rn : (r.map jK)≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  have root (x:L) (hx:x∈E) : (r.map jK).eval x=0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  have cnt (x:L) (hx:x∈E) : (zeroSeeds x).card ≤ mixed q f.F := by
    by_contra! large
    have short (n:ℕ) : (c.coeff n).natDegree<(zeroSeeds x).card :=
      (coefficient_mixed_height f.F q _ 1 0 n le_rfl).trans_lt large
    have ev (z:K) (hz:z∈zeroSeeds x) : X-C x∣(c.map (evalRingHom z)).map jK :=
      dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
    have div := divisor_interpolate jK c (X-C x) (zeroSeeds x) short ev z₀
    apply (roots x (root x hx)).1
    rw [NativeAt.constant_specialization6411 base]
    exact dvd_iff_isRoot.mp div
  let bad:=E.biUnion zeroSeeds
  have price : bad.card ≤ r.natDegree*mixed q f.F := by
    have n := Finset.card_biUnion_le (s:=E) (t:=zeroSeeds)
    have le := Finset.sum_le_sum cnt
    have rc : E.card ≤ r.natDegree := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [natDegree_map]))
    exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) rc))
  refine ⟨bad,price,?_⟩
  intro z hz good
  let nz:=native z hz
  have mid' : nz.D.gj 1=0 := by rw [nz.middle_specialization,mid,Polynomial.map_zero]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
  intro x
  simp only [aeval_def,eval₂_eq_eval_map]
  by_cases hx:(r.map jK).eval x=0
  · right
    have xmem:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx)
    have cc : ((c.map (evalRingHom z)).map jK).eval x≠0 := by
      intro zz
      exact good (Finset.mem_biUnion.mpr ⟨x,xmem,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
    have ax : ((nz.D.gj 2).map jK).eval x=0 := by
      rw [nz.leading_specialization,←spatial_eval_seed6411, (roots x hx).2,eval_zero]
    have eq : nz.D.f1=(evalZContact f.F z).coeff 1 := by
      rw [←nz.contact]
      unfold KerD45Data.f1
      rfl
    rw [←eq,native_zero_middle_slope nz.D mid',eval_add,eval_mul,eval_C,eval_C,
      Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
      NativeAt.constant_specialization6411 nz]
    exact cc
  · exact Or.inl hx

#print axioms native_exterior_units6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverNativeUnits6411

-- Source unit ExteriorBreaker6419.lean
section UnitOfExteriorBreaker6419
set_option Elab.async false

/-! ### `JetCap1` Exterior Structural Breaker (`64.19+`):
Proves `JetCap1 p n` (`n + i < j → (p.coeff j).coeff i = 0`) for the graded shear resultant
at exterior common roots of `((F.coeff 1).coeff 4)` and its derivative, cutting the imposed
exterior test slope in half again from `4*h` (`JetCap2`) to `2*h` (`j ≤ J + 3*s + 2*h`)
with the exact same intercept `J + 3*s`. -/

namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker

open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index

section ExteriorTestsSlope2

variable {K₀ : Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T : ℕ}

abbrev ExteriorTests2 (b J s cap deg : ℕ) :=
  Σ h : Fin b, Fin (J + 3 * s + 2 * h.val + 1) × Fin (cap + 1) × Fin deg

noncomputable def exteriorTests2 (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (b J cap : ℕ) :
    Global K₀ w W s q T →ₗ[K₀] (ExteriorTests2 b J s cap rho.natDegree → K₀) :=
  LinearMap.pi fun ⟨h, j, l, i⟩ =>
    (lcoeff K₀ i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2 * h.val)).comp
      (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
        (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (nativeResMap6411 F))))))

theorem exteriorTests2_dvd (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hm : rho.Monic)
    (b J cap : ℕ) (u : Global K₀ w W s q T) (hu : exteriorTests2 F rho b J cap u = 0)
    {h j l : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) (hl : l ≤ cap) :
    rho ∣ hasseDeriv (2 * h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l) := by
  by_cases one : rho = 1
  · rw [one]; exact one_dvd _
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  ext i
  rw [coeff_zero]
  by_cases hi : i < rho.natDegree
  · exact congrFun hu ⟨⟨h, hh⟩, ⟨j, Nat.lt_succ_of_le hj⟩, ⟨l, by omega⟩, ⟨i, hi⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))

theorem exteriorTests2_root {L₀ : Type*} [Field L₀] (e : K₀ →+* L₀)
    (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hm : rho.Monic) (b J cap : ℕ)
    (u : Global K₀ w W s q T) (hu : exteriorTests2 F rho b J cap u = 0)
    {h j l : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) (hl : l ≤ cap)
    {x : L₀} (hx : (rho.map e).eval x = 0) :
    (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2 * h) = 0 := by
  obtain ⟨v, hv⟩ := exteriorTests2_dvd F rho hm b J cap u hu hh hj hl
  rw [taylor_coeff, hasseDeriv_map, hv, Polynomial.map_mul, eval_mul, hx, zero_mul]

theorem exteriorTests2_card (b J s cap deg : ℕ) :
    Fintype.card (ExteriorTests2 b J s cap deg) =
    (∑ h : Fin b, (J + 3 * s + 2 * h.val + 1)) * (cap + 1) * deg := by
  simp only [ExteriorTests2, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_mul, Nat.mul_assoc]

private theorem exterior_swap_coeff2 {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b = (P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add, Polynomial.map_add, coeff_add, hu, hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial, Finsupp.single_apply]
      by_cases a = i <;> by_cases b = j <;> simp [*, eq_comm]

theorem exteriorTests2_low {L₀ : Type} [Field L₀] [CharP L₀ 2] {H : ℕ}
    (e : K₀ →+* L₀) (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hr : rho.Monic)
    (b J : ℕ) (u : Global K₀ w W s q T) (hw : 0 < w) (height : B6402MixedDegree.mixed q F ≤ H)
    (hu : exteriorTests2 F rho b J (T + s * H) u = 0) {x : L₀} (hx : (rho.map e).eval x = 0)
    {h j : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) :
    ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2 * h) = 0 := by
  ext l
  rw [coeff_zero, exterior_shift_coord6411]
  by_cases good : l ≤ T + s * H
  · exact exteriorTests2_root e F rho hr b J (T + s * H) u hu hh hj good hx
  · have hz : (Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l = 0 := by
      ext a
      rw [coeff_zero, exterior_swap_coeff2]
      by_contra ne
      have z := B6402RegularSystem.resultant_weight F (source q T u) q H T s height
        (source_bounds hw u).2.2.2 a j l ne
      simp only [zero_mul, zero_add, one_mul] at z
      omega
    rw [hz, Polynomial.map_zero, map_zero, coeff_zero]

end ExteriorTestsSlope2

section TightJetCap1

private def JetCap1 {R : Type*} [CommRing R] (p : R[X][X]) (n : ℕ) : Prop :=
  ∀ (i j : ℕ), n + i < j → (p.coeff j).coeff i = 0

private theorem jet1_add {R : Type*} [CommRing R] {p q : R[X][X]} {n : ℕ}
    (hp : JetCap1 p n) (hq : JetCap1 q n) : JetCap1 (p + q) n := by
  intro i j e; simp only [coeff_add, hp i j e, hq i j e, zero_add]

private theorem jet1_mul {R : Type*} [CommRing R] {p q : R[X][X]} {m n : ℕ}
    (hp : JetCap1 p m) (hq : JetCap1 q n) : JetCap1 (p * q) (m + n) := by
  intro i j e
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  have eq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases h : m + xy.1 < ab.1
  · rw [hp _ _ h, zero_mul]
  · rw [hq _ _ (by omega), mul_zero]

private theorem jet1_pow {R : Type*} [CommRing R] {p : R[X][X]} {n : ℕ}
    (hp : JetCap1 p n) (k : ℕ) : JetCap1 (p ^ k) (k * n) := by
  induction k with
  | zero =>
    intro i j hj
    have pos : j ≠ 0 := by omega
    have e : (1 : R[X][X]).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
    rw [pow_zero, e, coeff_zero]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact jet1_mul ih hp

private theorem jet1_mono {R : Type*} [CommRing R] {p : R[X][X]} {m n : ℕ}
    (hp : JetCap1 p m) (h : m ≤ n) : JetCap1 p n := by
  intro i j e; exact hp _ _ (by omega)

private theorem jet1_constant {R : Type*} [CommRing R] (p : R[X]) : JetCap1 (C p : R[X][X]) 0 := by
  intro i j h
  have e : j ≠ 0 := by omega
  simp [coeff_C, e]

private theorem jet1_Y {R : Type*} [CommRing R] : JetCap1 (X : R[X][X]) 1 := by
  intro i j h
  have e : j ≠ 1 := by omega
  simp [coeff_X, Ne.symm e]

private theorem jet1_sum {R ι : Type*} [CommRing R] (s : Finset ι) (p : ι → R[X][X]) (n : ℕ)
    (h : ∀ a ∈ s, JetCap1 (p a) n) : JetCap1 (∑ a ∈ s, p a) n := by
  intro i j b
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => h a ha i j b)

private theorem jet1_scored_block {R : Type*} [CommRing R] (A B₁ lin : R[X][X]) (c : R[X])
    (J s d e k : ℕ) (free : JetCap1 A 4) (slope : JetCap1 B₁ 2) (shear : JetCap1 lin 3)
    (edge : e = d - J) (grade : d ≤ J + s) (kr : k + e ≤ s) (kn : k + e ≤ d) :
    JetCap1 (C c * lin ^ e * A ^ k * B₁ ^ (s - e - k) * (X : R[X][X]) ^ (d - e - k)) (J + 3 * s) := by
  have h := jet1_mul (jet1_mul (jet1_mul (jet1_mul (jet1_constant c) (jet1_pow shear e))
    (jet1_pow free k)) (jet1_pow slope (s - e - k))) (jet1_pow jet1_Y (d - e - k))
  apply jet1_mono h
  simp only [zero_add, Nat.mul_one]
  omega

private theorem padded_mul1 {R : Type*} [CommRing R] (F G H : R[X]) (n m : ℕ)
    (hn : G.natDegree ≤ n) (hm : H.natDegree ≤ m) (hf : F.natDegree ≤ 1) :
    resultant F (G * H) 1 (n + m) = resultant F G 1 n * resultant F H 1 m := by
  let g := G.natDegree
  let h := H.natDegree
  have nr : n = g + (n - g) := by dsimp only [g]; omega
  have mr : m = h + (m - h) := by dsimp only [h]; omega
  have lhs : n + m = (g + h) + ((n - g) + (m - h)) := by dsimp only [g, h]; omega
  have mul := resultant_mul_right F G H 1 hf
  rw [lhs, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le, mul]
  rw [nr, resultant_add_right_deg _ _ _ _ _ (by rfl : G.natDegree ≤ g)]
  rw [mr, resultant_add_right_deg _ _ _ _ _ (by rfl : H.natDegree ≤ h)]
  simp only [← nr, ← mr, pow_add]
  ring

private theorem padded_pow1 {R : Type*} [CommRing R] (F H : R[X]) (n : ℕ)
    (hH : H.natDegree ≤ 1) (hf : F.natDegree ≤ 1) :
    resultant F (H ^ n) 1 n = (resultant F H 1 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padded_mul1 F (H ^ n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih, pow_succ]

private theorem diagonal_coeff1 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ) (h : Homogeneous d G) :
    G.coeff k = C ((G.coeff k).coeff (d - k)) * X ^ (d - k) := by
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  by_cases e : j = d - k
  · subst j; simp
  · rw [coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm e), h _ _ (by omega)]

private theorem diagonal_vanish1 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ)
    (h : Homogeneous d G) (dk : d < k) : G.coeff k = 0 := by
  apply Polynomial.ext
  intro j
  rw [h _ _ (by omega), coeff_zero]

private theorem mapped_homogeneous1 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (G : R[X][X]) (d : ℕ) (h : Homogeneous d G) : Homogeneous d (G.map (Polynomial.mapRingHom φ)) := by
  intro k j e
  simp only [coeff_map, Polynomial.coe_mapRingHom, h k j e, map_zero]

private theorem res_mapped_shear1 {R : Type*} [CommRing R] [CharP R 2] (F : R[X][X][X])
    (a b : R[X]) : resultant F (nativeLinear a b) 1 1 = C a * F.coeff 0 + C b * X * F.coeff 1 := by
  rw [resultant_deg1_char2]
  simp [Finset.sum_range_succ, nativeLinear, coeff_mul_X, add_comm]

private theorem mapped_line1 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B) (a b : R) :
    (nativeLinear a b).map (Polynomial.mapRingHom φ) = nativeLinear (φ a) (φ b) := by
  simp only [nativeLinear, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_mapRingHom]

private theorem resolved_graded_jets1 {R : Type*} [CommRing R] [CharP R 2]
    (F G : R[X][X][X]) (a b : R[X]) (J s d e : ℕ)
    (linear : F.natDegree ≤ 1) (gdeg : G.natDegree ≤ s - e) (graded : Homogeneous (d - e) G)
    (ee : e = d - J) (es : e ≤ s) (ds : d ≤ J + s)
    (free : JetCap1 (F.coeff 0) 4) (slope : JetCap1 (F.coeff 1) 2)
    (shear : JetCap1 (C a * F.coeff 0 + C b * X * F.coeff 1) 3) :
    JetCap1 (resultant F (nativeLinear a b ^ e * G) 1 s) (J + 3 * s) := by
  classical
  let lin := nativeLinear a b
  have ldeg : lin.natDegree ≤ 1 := by
    dsimp only [lin, nativeLinear]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; decide
  have lp : (lin ^ e).natDegree ≤ e := (natDegree_pow_le_of_le e ldeg).trans (by simp)
  change JetCap1 (resultant F (lin ^ e * G) 1 s) _
  have h := padded_mul1 F (lin ^ e) G e (s - e) lp gdeg linear
  rw [Nat.add_sub_of_le es] at h
  rw [h, padded_pow1 F lin e ldeg linear, show resultant F lin 1 1 = _ from res_mapped_shear1 F a b,
    resultant_deg1_char2, Finset.mul_sum]
  apply jet1_sum
  intro k hk
  have ks : k ≤ s - e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases dk : k ≤ d - e
  · rw [diagonal_coeff1 G _ _ graded]
    have ej := jet1_scored_block (F.coeff 0) (F.coeff 1) (C a * F.coeff 0 + C b * X * F.coeff 1)
      ((G.coeff k).coeff (d - e - k)) J s d e k free slope shear ee ds (by omega) (by omega)
    convert ej using 1 <;> ring
  · rw [diagonal_vanish1 G _ _ graded (by omega), zero_mul, zero_mul, mul_zero]
    intro i j _; simp

private theorem native_graded_jet1_cap {R F : Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
    (φ : F[X][X] →+* R[X]) (f : R[X][X][X]) (a : F[X][X]) (w W s q T J : ℕ) (hw : 0 < w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a) → F)
    (linear : f.natDegree ≤ 1) (free : JetCap1 (f.coeff 0) 4) (slope : JetCap1 (f.coeff 1) 2)
    (shear : JetCap1 (C (φ a) * f.coeff 0 + C (φ a.derivative) * X * f.coeff 1) 3) :
    JetCap1 (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J + 3 * s) := by
  classical
  let Ds := Grades w W s q T J a.natDegree (seedDegree a)
  let r : Ds → ℕ := fun d => cut J d.val.val
  let B (d : Ds) := (gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
  let H (d : Ds) := nativeLinear (φ a) (φ a.derivative) ^ (r d) * B d
  have term (d : Ds) : JetCap1 (resultant f (H d) 1 s) (J + 3 * s) := by
    obtain ⟨_, sl, _, _⟩ := source_bounds hw
      (B6407GradedShear.extend w (W - tax w a.natDegree J d.val.val) (s - cut J d.val.val) q
        (T - cut J d.val.val * (q + seedDegree a)) (d.val.val - cut J d.val.val) (fun i => u ⟨d, i⟩))
    have gr := diagonal_source hw (fun i => u ⟨d, i⟩)
    change Homogeneous (d.val.val - r d) (gradedSlice a w W s q T J u d) at gr
    change (gradedSlice a w W s q T J u d).natDegree ≤ s - r d at sl
    have rr := d.property.2.1
    change r d ≤ s at rr
    exact resolved_graded_jets1 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
      (natDegree_map_le.trans sl) (mapped_homogeneous1 φ _ _ gr) rfl rr
      (by dsimp only [r, cut] at rr; omega) free slope shear
  have gs : (gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d : Ds, H d := by
    change (∑ d : Ds, nativeLinear a a.derivative ^ (r d) * gradedSlice a w W s q T J u d).map _ = _
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, mapped_line1, H, B]
  rw [gs]
  have addRes : resultant f (∑ d : Ds, H d) 1 s = ∑ d : Ds, resultant f (H d) 1 s := by
    simp only [resultant_deg1_char2, finsetSum_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [addRes]
  exact jet1_sum _ _ _ (fun d _ => term d)

private theorem chart_zero1 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 0 = (p.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 0 = _
  rw [taylor_coeff_zero, Polynomial.coe_mapRingHom]

private theorem chart_one1 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 1 = (p.derivative.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 1 = _
  rw [taylor_coeff, hasseDeriv_one, Polynomial.coe_mapRingHom, derivative_map]

private theorem slope_odd_coeffs1 (F : ContactPoly (Polynomial K)) (lin : F.natDegree ≤ 1)
    (inv : contactDeriv F = 0) : (F.coeff 1).coeff 1 = 0 ∧ (F.coeff 1).coeff 3 = 0 := by
  have d := (contact_coefficients F lin inv).1
  have eq0 := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 0) d
  have eq2 := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 2) d
  simp only [coeff_derivative, coeff_zero] at eq0 eq2
  constructor
  · simpa using eq0
  · have cast : ((2 : ℕ) : K[X][X]) + 1 = 1 := by rw [Nat.cast_ofNat, CharTwo.two_eq_zero, zero_add]
    rw [cast, mul_one] at eq2
    exact eq2

theorem source_exterior_high_jetcap1 (e : K →+* L) (x : L) (F : ContactPoly (Polynomial K))
    (d : K[X][X]) (red : IsReduced ((F.coeff 1).coeff 4) d)
    (lin : F.natDegree ≤ 1) (inv : contactDeriv F = 0) (f0 : (F.coeff 0).natDegree ≤ 5)
    (f1 : (F.coeff 1).natDegree ≤ 4) (mid : (F.coeff 1).coeff 2 = 0)
    (van : ((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x)) = 0 ∧
           (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x) = 0 ∧
           (d.map (Polynomial.mapRingHom e)).eval (C x) = 0)
    (w W s q T J : ℕ) (hw : 1 < w) (u : Global K w W s q T)
    (cap : (changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap1 ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J + 3 * s) := by
  let φ := exteriorChart6411 e x
  let f := F.map (Polynomial.mapRingHom φ)
  have Fcoef0 (k n : ℕ) : ((f.coeff k).coeff n).coeff 0 =
      ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_zero1]
  have Fcoef1 (k n : ℕ) : ((f.coeff k).coeff n).coeff 1 =
      ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_one1]
  have top (k : ℕ) : (f.coeff k).natDegree ≤ (F.coeff k).natDegree := by
    change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree ≤ _
    simp only [coeff_map, Polynomial.coe_mapRingHom]
    exact natDegree_map_le
  obtain ⟨one, three⟩ := slope_odd_coeffs1 F lin inv
  have fa (j : ℕ) (small : 4 < j) : ((f.coeff 0).coeff j).coeff 0 = 0 := by
    by_cases h : 5 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)), coeff_zero]
    · have z : j = 5 := by omega
      rw [z, Fcoef0, contact_leading F lin inv]
      exact van.2.1
  have fb0 (j : ℕ) (small : 0 < j) : ((f.coeff 1).coeff j).coeff 0 = 0 := by
    by_cases h : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)), coeff_zero]
    · rw [Fcoef0]
      have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.1
  have fb1 (j : ℕ) (small : 0 < j) : ((f.coeff 1).coeff j).coeff 1 = 0 := by
    by_cases h : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)), coeff_zero]
    · rw [Fcoef1]
      have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.2.1
  have capA : JetCap1 (f.coeff 0) 4 := by
    intro i j hj
    cases i with
    | zero => exact fa j (by omega)
    | succ i' =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), coeff_zero]
  have capB : JetCap1 (f.coeff 1) 2 := by
    intro i j hj
    match i with
    | 0 => exact fb0 j (by omega)
    | 1 => exact fb1 j (by omega)
    | i' + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))), coeff_zero]
  have den0 : (φ d).coeff 0 = 0 := (chart_zero1 e x d).trans van.2.2
  have capLin : JetCap1 (C (φ d) * f.coeff 0 + C (φ d.derivative) * X * f.coeff 1) 3 := by
    apply jet1_add
    · intro i j hj
      rw [coeff_C_mul]
      match i with
      | 0 => rw [mul_coeff_zero, den0, zero_mul]
      | 1 =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, den0, zero_mul, zero_add, fa j (by omega), mul_zero]
      | i' + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), mul_zero, coeff_zero]
    · exact jet1_mono (jet1_mul (jet1_mul (jet1_constant (φ d.derivative)) jet1_Y) capB) (by decide)
  obtain ⟨ci, cs, cw, ct⟩ := source_bounds (show 0 < w by omega) u
  obtain ⟨v, ve⟩ := gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
  have bound := native_graded_jet1_cap φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) capA capB capLin
  rw [ve] at bound
  have eq := resultant_map_map (R := BiPoly (Polynomial K)) (S := BiPoly (Polynomial L))
    F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
  exact (congrArg (fun p : L[X][X][X] => JetCap1 p (J + 3 * s)) eq).mp bound

end TightJetCap1

section DescentAndCapture

private theorem exterior_factorization_jetcap1 (r : K[X]) (mon : r.Monic)
    (simple : ∀ x : L, (r.map jK).rootMultiplicity x ≤ 1) :
    r.map jK = ∏ x ∈ (r.map jK).roots.toFinset, (X - C x) := by
  classical
  let p := r.map jK
  have nd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr (by
    intro x
    rw [count_roots]; exact simple x)
  change p = (p.roots.toFinset.val.map (fun x : L => X - C x)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd]
  exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)

private theorem shift_chart_spatial_jetcap1 (x : L) (Q : BiPoly (Polynomial K)) (n j : ℕ) :
    ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n =
    ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n := by
  apply Polynomial.ext
  intro l
  rw [exterior_shift_coord6411]
  rw [coeff_map]
  change _ = ((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
  exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm

/-- `JetCap1` (`2*h` slope) exterior factor theorem for arbitrary exterior depth `depthE`. -/
theorem native_exterior_factor_jetcap1 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (mid : (f.F.coeff 1).coeff 2 = 0)
    (W s T J depthE : ℕ)
    (ρ : K[X]) (mon : ρ.Monic) (simple : ∀ x : L, (ρ.map jK).rootMultiplicity x ≤ 1)
    (root : ∀ x : L, (ρ.map jK).eval x = 0 →
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x)) ≠ 0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x)) = 0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x) = 0 ∧
        (den.map (Polynomial.mapRingHom jK)).eval (C x) = 0)
    (u : Global K wY W s q T)
    (cap : (changedOrdinate (shearRatio den) (source q T u)).natDegree ≤ J)
    (tests : exteriorTests2 f.F ρ depthE J (T + s * mixed q f.F) u = 0) :
    spatialEmbed6411 (ρ ^ (2 * depthE)) ∣ resultant f.F (source q T u) 1 s := by
  classical
  let G := source q T u
  let Q := resultant f.F G 1 s
  let e := Polynomial.mapRingHom jK
  let FL := mapCPoly e f.F
  let sourceL := mapCPoly e G
  have ci := source_bounds (wY := wY) (by decide) u
  have lin : FL.natDegree ≤ 1 := by
    dsimp only [FL, mapCPoly, Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans f.slope.le
  have dg : sourceL.natDegree ≤ s := by
    dsimp only [sourceL, mapCPoly, Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans ci.2.1
  have invF : contactDeriv FL = 0 := by rw [← mapCPoly_contact, f.invariant, map_zero]
  have invG : contactDeriv sourceL = 0 := by
    change contactDeriv (mapCPoly e G) = 0
    rw [← mapCPoly_contact, show contactDeriv G = 0 from ci.1, map_zero]
  have equiv : resultant FL sourceL 1 s = liftExterior6411 jK Q := by
    exact resultant_map_map (R := BiPoly (Polynomial K)) (S := BiPoly (Polynomial L)) f.F G 1 s
      (liftExterior6411 jK)
  have rn : ρ.map jK ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset
    (exterior_factorization_jetcap1 ρ mon simple) depthE
  intro x hx
  have z : (ρ.map jK).eval x = 0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨un, van⟩ := root x z
  have regular : ¬C ((X : L[X][X]) - C (C x)) ∣ FL.coeff 1 := by
    intro hyp
    rw [C_dvd_iff_dvd_coeff] at hyp
    have div := hyp 0
    have zz := dvd_iff_isRoot.mp div
    apply un
    change ((FL.coeff 1).coeff 0).eval (C x) = 0 at zz
    simpa only [FL, mapCPoly, Polynomial.coe_mapRingHom, coeff_map, e] using zz
  have high := source_exterior_high_jetcap1 jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
    wY W s q T J (by decide) u cap
  let QL := resultant FL sourceL 1 s
  rw [← equiv]
  apply B6402RegularLocator.locator_of_tests FL sourceL x 0 depthE s QL.natDegree 0 lin dg invF invG regular
  · change QL.natDegree ≤ QL.natDegree + 4 * s; omega
  · intro i j h; omega
  · intro i hi j _ _
    rw [equiv]
    by_cases low : j ≤ J + 3 * s + 2 * i
    · exact exteriorTests2_low jK f.F ρ mon depthE J u (by decide) le_rfl tests z hi low
    · rw [shift_chart_spatial_jetcap1]
      exact high (2 * i) j (by omega)

private theorem exterior_generic_power6419 {K₀ : Type} [Field K₀] [CharP K₀ 2] (n : ℕ) (h : n ≤ 5) :
    Bounds ((X : Fibre K₀) ^ n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K₀)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X : Fibre K₀)) ^ n).coeff 0) _ _ _ at b
  rw [← map_pow, coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

/-- Cleared exterior interpolation using `ExteriorTests2` (`2*h` slope from `JetCap1`). -/
theorem interpolate_cleared_exterior6419 {K₀ : Type} [Field K₀] [CharP K₀ 2]
    {I₀ R E : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype E]
    {w W WF s q T H J JB : ℕ}
    (hw : 1 < w) (hs : 1 ≤ s) (hH : H ≤ T) (hJB : W / (w - 1) ≤ JB ∨ J + s ≤ JB)
    (x : I₀ ↪ K₀) (y : I₀ → K₀[X]) (reg : R → I₀) (ex : E → I₀)
    (regularSites : Finset I₀) (depth : ℕ)
    (k m b : I₀ → ℕ) (br : R → ℕ) (be er : E → ℕ)
    (cover : ∀ i ∈ regularSites, ∃ r, reg r = i ∧ br r = depth)
    (mark : ∀ i, b i ≠ 0 →
      (∃ r : R, reg r = i ∧ br r = b i) ∨ (∃ r : E, ex r = i ∧ be r = b i))
    (fc : KerDIdx w WF 1 → K₀[X]) (F : ContactPoly (Polynomial K₀))
    (heq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1) (height : mixed q F ≤ H)
    (irr : Irreducible F) (slope : F.natDegree = 1) (inv : contactDeriv F = 0)
    (fweight : wdeg w F ≤ WF) (hwf : w - 1 ≤ WF)
    (quartic : (F.coeff 1).natDegree = 4)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j, (F.coeff j).natDegree ≤ 5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i, ∃ a b, a + b = k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (hy : ∀ i, (y i).natDegree ≤ q)
    (d : K₀[X][X]) (dn : d ≠ 0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree = 4)
    (kreg : ∀ r, k (reg r) = 2)
    (regF : ∀ r, evalXAt (F.coeff 1) (x (reg r)) ≠ 0)
    (L₀ : E → Fibre K₀) (db : E → ℕ)
    (hd : ∀ i, db i ≤ JB) (hLne : ∀ i, L₀ i ≠ 0)
    (er5 : ∀ i, er i ≤ 5) (hL : ∀ i, Bounds (L₀ i) 0 (db i) H)
    (exForm : ∀ r, (localized (x (ex r)) (y (ex r)) fc).coeff 0 = (X : Fibre K₀) ^ (er r) * L₀ r)
    (rho : K₀[X]) (pn : rho ≠ 0) (away : ∀ i, rho.eval (x i) ≠ 0) (depthE old : ℕ)
    (wide : W = old + 2 * depthE * rho.natDegree)
    (jetFactor : ∀ u : Global K₀ w W s q T, (changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J →
      exteriorTests2 F rho depthE J (T + s * H) u = 0 →
      spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant F (source q T u) 1 s)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (ExceptionalRows E s JB T H be) +
        Fintype.card (ExteriorTests2 depthE J s (T + s * H) rho.natDegree) +
        Fintype.card (GradedSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K₀)) (excluded : Finset K₀), Q' ≠ 0 ∧ Q'.natDegree ≤ J + 4 * s ∧
      excluded.card ≤ Fintype.card R * H ∧
      (∀ j a, ((Q'.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q' w + 2 * depth * regularSites.card ≤ old + s * (WF - (w - 1)) ∧
      (∀ i, resultantOrder (m i) (k i) s ≤
        lineOrd Q' (x i) (y i) + (if i ∈ regularSites then 2 * depth else 0)) ∧
      ∀ z ∉ excluded, ∀ (P : K₀[X]) (fits : Finset I₀), P.natDegree ≤ w → evalContact (evalZContact F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (x i) = (y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old < (∑ i, if i ∈ fits then 2 * m i else 2 * b i) →
        BCHKSSubstitutionVanish.triEval Q' z P = 0 := by
  obtain ⟨u, v, paid, proper, capG, primary, rtests, etests⟩ :=
    interpolate_with_exterior_rows6411 hw hs hH hJB x y hy k m reg ex br (fun r => m (reg r)) be
      fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X : Fibre K₀) ^ er i) L₀ db hd hLne
      (fun i => exterior_generic_power6419 (er i) (er5 i)) hL (exteriorTests2 F rho depthE J (T + s * H)) surplus
  have gs := (source_bounds ((by decide : 0 < 1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree ≤ J + 4 * s :=
    B6407GradedShear.native_resultant_cap (R := K₀[X][X]) (F := FractionRing K₀[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2 * depthE) old wide
    (jetFactor u capG paid) proper bound primary rtests L₀ exForm etests

/-- Large-family exterior locator package with `JetCap1` (`2*h` slope) at arbitrary exterior depth `depthE`. -/
theorem native_exterior_package_jetcap1 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (mid : d.D.gj 1 = 0) (clean : MiddleStable f z) (den : K[X][X])
    (red : IsReduced ((f.F.coeff 1).coeff 4) den) (large : 1000000 < S.card) :
    ∃ (rho : K[X]), rho ≠ 0 ∧ (∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0) ∧
      ((denominator (d.D.gj 2)).natDegree ≤ rho.natDegree + d.D.n0 + (nativeFiniteOneSites d.D).card +
        B6407H16Total.nativeExceptional d.D + d.D.n3 + (d.D.W_F - wY + 1 - B6407P0Profile.fitLoad d.D)) ∧
      ∃ (bad : Finset K), bad.card ≤ 10000000000000000 * q ∧
        (∀ t ∈ S, t ∉ bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t))) ∧
        (∀ W s T J depthE : ℕ,
          ∀ u : Global K wY W s q T,
            (changedOrdinate (shearRatio den) (source q T u)).natDegree ≤ J →
            exteriorTests2 f.F rho depthE J (T + s * mixed q f.F) u = 0 →
            spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant f.F (source q T u) 1 s) := by
  classical
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have upper := window.weightCap
  have ht := window.height
  have qsmall : q ≤ 2 := by omega
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by omega
  obtain ⟨r, mon, degree, simple, count, points⟩ :=
    native_exterior_family6411 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree count points
  have gm := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := native_exterior_units6411 S P Az use z d gm r mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : r.natDegree ≤ 367126 := by omega
  have cm : r.natDegree * mixed q f.F ≤ 367126 * (42 * q) := Nat.mul_le_mul dr ht
  have reserve : 367126 * (42 * q) ≤ 10000000000000000 * q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide)
  refine ⟨r, mon.ne_zero, ?_, count, bad, price.trans (cm.trans reserve), units, ?_⟩
  · intro i zeros
    have mapped : (r.map jK).eval (jK (BinaryIRSProfile.domain i)) = 0 := by rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  · intro W s T J depthE u cap tests
    exact native_exterior_factor_jetcap1 f den red gm W s T J depthE r mon simple
      (fun x hx => (points x hx).2.2) u cap tests

end DescentAndCapture

end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
end UnitOfExteriorBreaker6419

-- Source unit ExteriorNativeCapture6412.lean
section UnitOfExteriorNativeCapture6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear B6407NativeLabelAssembly
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow eval_linePow)
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6419ExteriorBreaker
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def spatialCap12 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) : ℕ :=
  2*(p.base*1479061+(∑ i,missed p f i)+(p.b+p.boost)*(three f).card)-1


def NativeExteriorSurplus641112 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := p.s
  let J := p.J
  let T := q*p.seed
  let H := mixed q f.F
  let W := spatialCap12 p f+1840*rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i,Fintype.card (Seeds (primary p f i) S q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) S (missed p f i.val) J (T+S*H)))+
    Fintype.card (ExceptionalRows E S (J+S) T H (fun e => missed p f e.val))+
    Fintype.card (ExteriorTests 920 J S (T+S*H) rho.natDegree)+
    Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (S-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E S (J+S) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor641112 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap12 p f+1840*rho.natDegree) p.s q (q*p.seed),
    (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤ p.J →
    exteriorTests6411 f.F rho 920 p.J (q*p.seed+p.s*mixed q f.F) u=0 →
    spatialEmbed6411 (rho^1840) ∣ resultant f.F (source q (q*p.seed) u) 1 p.s

def NativeExteriorSurplus6419 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := p.s
  let J := p.J
  let T := q*p.seed
  let H := mixed q f.F
  let W := spatialCap12 p f+3190*rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i,Fintype.card (Seeds (primary p f i) S q T))+
    (∑ i : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) S (missed p f i.val) J (T+S*H)))+
    Fintype.card (ExceptionalRows E S (J+S) T H (fun e => missed p f e.val))+
    Fintype.card (ExteriorTests2 1595 J S (T+S*H) rho.natDegree)+
    Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (S-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E S (J+S) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor6419 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap12 p f+3190*rho.natDegree) p.s q (q*p.seed),
    (changedOrdinate (shearRatio d) (source q (q*p.seed) u)).natDegree≤ p.J →
    exteriorTests2 f.F rho 1595 p.J (q*p.seed+p.s*mixed q f.F) u=0 →
    spatialEmbed6411 (rho^3190) ∣ resultant f.F (source q (q*p.seed) u) 1 p.s

private theorem ext_tail_at6411 {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (mid : (f.F.coeff 1).coeff 2=0) (i : I) (hi : i∈exceptionalSites f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 (tailDegree f i) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
        (X:Fibre K)^(tailPower f i)*L := by
  obtain ⟨ord,ex⟩ := (Finset.mem_filter.mp hi).2
  rcases ord with one|two
  · obtain ⟨L,n,cap,eq⟩ := exceptional_fibre f height i ex
    exact ⟨L,n,by simpa only [tailDegree,one,ite_true] using cap,
      by simpa only [tailPower,one,ite_true] using eq⟩
  · obtain ⟨L,n,cap,eq⟩ := exceptional_two_of_zero_middle f height mid i two ex
    have n1 : f.k i≠1 := by omega
    exact ⟨L,n,by simpa only [tailDegree,ite_eq_right n1] using cap,
      by simpa only [tailPower,ite_eq_right n1] using eq⟩

private theorem ext_tests_zero_b6411 (m s J cap : ℕ) :
    Fintype.card (B6402RegularSystem.Tests m s 0 J cap)=0 := by
  simp [B6402RegularSystem.Tests,B6402RegularSystem.Slice]

private theorem ext_regular_sum_r06411 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (hr : p.r=0)
    (f : Model u₀ u₁ q) (T H : ℕ) :
    (∑ r : ↥(regular f),Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T+p.s*H))) =
      (∑ i : ↥(regularSites f),Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T+p.s*H))) := by
  classical
  rw [Finset.sum_coe_sort (regular f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T+p.s*H)))]
  rw [Finset.sum_coe_sort (regularSites f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)))]
  have sub : regular f ⊆ regularSites f := by
    intro i hi
    obtain ⟨_,hk,hreg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hk,hreg⟩
  calc
    _ = ∑ i∈regular f,Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_,hk,hreg⟩ := Finset.mem_filter.mp hi
      have hne : f.k i≠1 := by omega
      simp [primaryTest,missed,hk,hne,hreg]
    _ = _ := by
      apply Finset.sum_subset sub
      intro i hi hnot
      obtain ⟨_,h12,hreg⟩ := Finset.mem_filter.mp hi
      rcases h12 with h1|h2
      · have hm : missed p f i=0 := by simp [missed,h1,hreg,hr]
        rw [hm,ext_tests_zero_b6411]
      · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩)).elim

theorem model_exterior_capture_r0641112 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤ p.s) (hH : mixed q f.F≤ q*p.seed) (room : 4≤ p.J+p.s) (wf : wY-1≤ f.WF)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (jetFactor : NativeExteriorFactor641112 p f d rho) (test : NativeExteriorSurplus641112 p f d rho) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤ p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card ≤ spatialCap12 p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        spatialCap12 p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R→ I := Subtype.val
  let ex : E→ I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6411 f le_rfl mid e.val e.property
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ p.b=p.b := ⟨⟨i,hi⟩,rfl,rfl⟩
  have mark (i : I) (n : missed p f i≠0) :
      (∃ r : R,reg r=i ∧ p.b=missed p f i) ∨
        (∃ e : E,ex e=i ∧ missed p f (ex e)=missed p f i) := by
    rcases missed_site p f i n with r|e
    · obtain ⟨_,h12,hreg⟩ := Finset.mem_filter.mp r
      rcases h12 with h1|h2
      · exact (n (by simp [missed,h1,hreg,hr])).elim
      · have hm : missed p f i=p.b := by simp [missed,h2,hreg]
        exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
    · exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
  have budget : (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed)))+
      (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J
        (q*p.seed+p.s*(mixed q f.F))))+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val))+
      Fintype.card (ExteriorTests 920 p.J p.s (q*p.seed+p.s*(mixed q f.F)) rho.natDegree)+
      Fintype.card (GradedSlots wY (spatialCap12 p f+1840*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap12 p f+1840*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_r06411 p hr f (q*p.seed) (mixed q f.F),f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩ := interpolate_cleared_exterior6411
    (w:=wY) (W:=spatialCap12 p f+1840*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away 920 (spatialCap12 p f) rfl jetFactor budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩

theorem model_exterior_capture_r06419 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hs : 1≤ p.s) (hH : mixed q f.F≤ q*p.seed) (room : 4≤ p.J+p.s) (wf : wY-1≤ f.WF)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (jetFactor : NativeExteriorFactor6419 p f d rho) (test : NativeExteriorSurplus6419 p f d rho) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤ p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤ q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card ≤ spatialCap12 p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        spatialCap12 p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R→ I := Subtype.val
  let ex : E→ I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6411 f le_rfl mid e.val e.property
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ p.b=p.b := ⟨⟨i,hi⟩,rfl,rfl⟩
  have mark (i : I) (n : missed p f i≠0) :
      (∃ r : R,reg r=i ∧ p.b=missed p f i) ∨
        (∃ e : E,ex e=i ∧ missed p f (ex e)=missed p f i) := by
    rcases missed_site p f i n with r|e
    · obtain ⟨_,h12,hreg⟩ := Finset.mem_filter.mp r
      rcases h12 with h1|h2
      · exact (n (by simp [missed,h1,hreg,hr])).elim
      · have hm : missed p f i=p.b := by simp [missed,h2,hreg]
        exact Or.inl ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hreg⟩⟩,rfl,hm.symm⟩
    · exact Or.inr ⟨⟨i,e⟩,rfl,rfl⟩
  have budget : (∑ i,Fintype.card (Seeds (primary p f i) p.s q (q*p.seed)))+
      (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J
        (q*p.seed+p.s*(mixed q f.F))))+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val))+
      Fintype.card (ExteriorTests2 1595 p.J p.s (q*p.seed+p.s*(mixed q f.F)) rho.natDegree)+
      Fintype.card (GradedSlots wY (spatialCap12 p f+3190*rho.natDegree-wdeg wY f.F) (p.s-1) q (q*p.seed-mixed q f.F) (p.J-4)
        d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (spatialCap12 p f+3190*rho.natDegree) p.s q (q*p.seed) p.J d.natDegree (seedDegree d))+
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (q*p.seed-mixed q f.F)))+
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) (q*p.seed) (mixed q f.F) (fun e => missed p f e.val)
        (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_r06411 p hr f (q*p.seed) (mixed q f.F),f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,drop,qn,qd,loss,seed,wt,ord,capture⟩ := interpolate_cleared_exterior6419
    (w:=wY) (W:=spatialCap12 p f+3190*rho.natDegree) (WF:=f.WF) (s:=p.s) (T:=q*p.seed) (H:=mixed q f.F) (J:=p.J) (JB:=p.J+p.s)
    (by decide) hs hH (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val≤4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away 1595 (spatialCap12 p f) rfl jetFactor budget
  have card : Fintype.card R≤2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q,drop,qn,qd,loss.trans (Nat.mul_le_mul_right _ card),seed,wt,ord,capture⟩


end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end UnitOfExteriorNativeCapture6412

-- Source unit ZeroMiddleHybridDebt6407.lean
section UnitOfZeroMiddleHybridDebt6407
set_option Elab.async false

-- merged module ZeroMiddleHybridClasses6407
section Merged_ZeroMiddleHybridClasses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Order zero, regular one, exceptional one, regular two, exceptional two,
and forced order three, in that order. -/
noncomputable def pointClass {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : Fin 6 :=
  if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
    if f.k i=2 then (if exceptional f i then 4 else 3) else 5

noncomputable def classSites {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (c : Fin 6) :=
  Finset.univ.filter fun i => pointClass f i=c

noncomputable def classCount {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (c : Fin 6) :=
  (classSites f c).card

def classOrder : Fin 6→ℕ := ![0,1,1,2,2,3]
def classMiss (p : Plan) : Fin 6→ℕ := ![0,p.r,p.u,p.b,p.v,0]
def classPrimary (p : Plan) : Fin 6→ℕ :=
  ![p.base,p.base+p.r,p.base+p.u,p.base+p.b,p.base+p.v,p.base+p.b+p.boost]

theorem classify_site {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I)
    (cap : f.k i≤3) :
    classOrder (pointClass f i)=f.k i ∧ classMiss p (pointClass f i)=missed p f i ∧
      classPrimary p (pointClass f i)=primary p f i := by
  interval_cases v : f.k i <;> by_cases e : exceptional f i <;>
    simp [pointClass,classOrder,classMiss,classPrimary,primary,missed,v,e,add_assoc]

private theorem sum_fibers {J M : Type} [Fintype J] [Semiring M] (classes : J→ Fin 6) (g : Fin 6→ M) :
    (∑ i,g (classes i))=∑ c,((Finset.univ.filter fun i => classes i=c).card:M)*g c := by
  classical
  have h := (Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ classes g).symm
  simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h

theorem sum_class {M : Type} [Semiring M] {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (g : Fin 6→ M) : (∑ i,g (pointClass f i))=∑ c,(classCount f c:M)*g c :=
  sum_fibers (pointClass f) g

theorem class_counts {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) :
    classCount f 0=count f.k 0 ∧
    classCount f 1=(B6407LowTangent.regularOnes f).card ∧
    classCount f 2=(B6407BetaMarked.finiteOnes f).card ∧
    classCount f 3=(B6407MixedTotal.regular f).card ∧
    classCount f 4=B6407H16Total.exceptionalCount f ∧
    classCount f 5=count f.k 3 := by
  classical
  let E₂ : Finset I := Finset.univ.filter (fun i => f.k i=2 ∧ exceptional f i)
  have ex₂ : E₂.card=B6407H16Total.exceptionalCount f := by
    let two := Finset.univ.filter (fun i : I => f.k i=2)
    have eq := Finset.card_filter_add_card_filter_not (s:=two) (exceptional f)
    have a : two.filter (exceptional f)=E₂ := by simp only [two,E₂,Finset.filter_filter]
    have b : two.filter (fun i => ¬exceptional f i)=B6407MixedTotal.regular f := by
      simp only [two,B6407MixedTotal.regular,Finset.filter_filter]
    rw [a,b] at eq
    unfold B6407H16Total.exceptionalCount count
    change E₂.card=two.card-(B6407MixedTotal.regular f).card
    omega
  have p (i : I) (c : Fin 6) :
      pointClass f i=c ↔
        ![f.k i=0,f.k i=1 ∧ ¬exceptional f i,f.k i=1 ∧ exceptional f i,
          f.k i=2 ∧ ¬exceptional f i,f.k i=2 ∧ exceptional f i,f.k i=3] c := by
    have h := cap i
    fin_cases c <;> interval_cases k : f.k i <;> by_cases ex : exceptional f i <;>
      simp [pointClass,k,ex]
  have eq (c : Fin 6) :
      classSites f c=![Finset.univ.filter (fun i => f.k i=0),
        B6407LowTangent.regularOnes f,B6407BetaMarked.finiteOnes f,B6407MixedTotal.regular f,E₂,
        Finset.univ.filter (fun i => f.k i=3)] c := by
    fin_cases c <;>
      (simp only [classSites,B6407LowTangent.regularOnes,B6407BetaMarked.finiteOnes,
        B6407MixedTotal.regular,E₂,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
       apply Finset.filter_congr
       intro i _
       exact p i _)
  unfold classCount count
  simp only [eq]
  exact ⟨rfl,rfl,rfl,rfl,ex₂,rfl⟩

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridClasses6407

-- merged module ZeroMiddleHybridDebt6407
section Merged_ZeroMiddleHybridDebt6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6402LocalMoments B6402ExceptionalSystem B6407MixedGradedShear
open B6407TotalDegree (seeds_exact)
open B6407LabelFibre (exceptional)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  let m := classPrimary p c
  let a := m-classOrder c
  let T : ℤ := q*p.seed
  (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
    ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*localMoment a (p.s-1))

def regularDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  if c=1 ∨ c=3 then
    Fintype.card (B6402RegularSystem.Tests
      (classPrimary p c-(if c=1 then p.s else 0)) p.s (classMiss p c) p.J (q*p.seed+p.s*H))
  else 0

def tailBill (s J T H depth d : ℕ) : ℤ :=
  ∑ i∈Finset.range depth,(((s:ℤ)+3*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))

def tailDebt (p : Plan) (q H : ℕ) (c : Fin 6) : ℤ :=
  if c=2 then tailBill p.s (p.J+p.s) (q*p.seed) H p.u 4 else
  if c=4 then tailBill p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0

def classDebt (p : Plan) (q H : ℕ) (n : Fin 6→ℕ) : ℤ :=
  ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+tailDebt p q H c)

theorem tail_bill_bound (s J T H depth d : ℕ) (hT : H≤ T) (hJ : d≤ J) :
    (∑ i : Fin depth,(((testBox s J T H i.val).card:ℤ)-(auxBox s J T H d i.val).card))≤
      tailBill s J T H depth d := by
  unfold tailBill
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  unfold testBox auxBox
  rw [card_box,card_box]
  have h : H≤ T+i.val*H := hT.trans (Nat.le_add_right ..)
  have j : d≤ J+5*i.val := hJ.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h,Nat.cast_sub j]
  have nn : 0≤((s:ℤ)+3*(i:ℕ)+1)*((d:ℤ)*H) := by positivity
  nlinarith only [nn]

private theorem class_regular {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (cap : f.k i≤3) :
    i∈regularSites f ↔ pointClass f i=1 ∨ pointClass f i=3 := by
  interval_cases k : f.k i <;> by_cases ex : exceptional f i <;> simp [regularSites,pointClass,k,ex]

private theorem class_exceptional {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (cap : f.k i≤3) :
    i∈exceptionalSites f ↔ pointClass f i=2 ∨ pointClass f i=4 := by
  interval_cases k : f.k i <;> by_cases ex : exceptional f i <;> simp [exceptionalSites,pointClass,k,ex]

private theorem class_tail_values {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (cap : f.k i≤3) (ex : i∈exceptionalSites f) :
    (pointClass f i=2 ∧ tailDegree f i=4) ∨ (pointClass f i=4 ∧ tailDegree f i=1) := by
  have h := (Finset.mem_filter.mp ex).2
  rcases h.1 with one|two
  · exact Or.inl ⟨by simp [pointClass,one,h.2],by simp [tailDegree,one]⟩
  · exact Or.inr ⟨by simp [pointClass,two,h.2],by simp [tailDegree,two]⟩

private theorem cast_sum_sub {J : Type*} [Fintype J] (a b : J→ℕ) :
    ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i) := by
  simp only [Nat.cast_sum,Finset.sum_sub_distrib]

theorem native_debt_le {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) (H : ℕ) (hT : H≤ q*p.seed) (Jroom : 4≤ p.J+p.s)
    (roomA : ∀ i,q*(p.s+2*primary p f i)≤ q*p.seed+1)
    (roomB : ∀ i,q*(p.s-1+2*(primary p f i-f.k i))≤ q*p.seed-H+1) :
    let T := q*p.seed
    let R := ↥(regularSites f)
    let E := ↥(exceptionalSites f)
    ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
      (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ)+
      Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val))-
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val)) ≤
      classDebt p q H (classCount f) := by
  classical
  let T := q*p.seed
  let R₀ := regularSites f
  let E₀ := exceptionalSites f
  let R := ↥R₀
  let E := ↥E₀
  have pFee (i : I) :
      (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
        Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i) := by
    have A := seeds_exact (primary p f i) p.s q T (roomA i)
    have B := seeds_exact (primary p f i-f.k i) (p.s-1) q (T-H) (roomB i)
    obtain ⟨k,_,pri⟩ := classify_site p f i (cap i)
    unfold primaryDebt
    rw [k,pri]
    dsimp only [T] at A B ⊢
    zify [hT] at A B
    omega
  have rFee (i : I) (hi : i∈R₀) :
      (Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T+p.s*H)):ℤ)=
        regularDebt p q H (pointClass f i) := by
    have selection := (class_regular f i (cap i)).mp hi
    obtain ⟨o,m,pri⟩ := classify_site p f i (cap i)
    unfold regularDebt primaryTest
    rw [ite_eq_left selection,m,pri,←o]
    rcases selection with eq|eq <;> simp [eq,classOrder,T]
  have rZero (i : I) (hi : i∉R₀) : regularDebt p q H (pointClass f i)=0 := by
    exact ite_eq_right (fun h => hi ((class_regular f i (cap i)).mpr h))
  have eFee (i : I) (hi : i∈E₀) :
      tailBill p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=tailDebt p q H (pointClass f i) := by
    obtain ⟨_,m,_⟩ := classify_site p f i (cap i)
    rcases class_tail_values f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [←m,a,b] <;> simp [tailDebt,classMiss,T]
  have eZero (i : I) (hi : i∉E₀) : tailDebt p q H (pointClass f i)=0 := by
    have off : ¬(pointClass f i=2 ∨ pointClass f i=4) :=
      fun h => hi ((class_exceptional f i (cap i)).mpr h)
    simp [tailDebt,(not_or.mp off).1,(not_or.mp off).2]
  have regEq : ((∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryTest p f r.val) p.s (missed p f r.val) p.J
        (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i) := by
    simp only [Nat.cast_sum]
    rw [Finset.sum_coe_sort R₀
      (fun r : I => (Fintype.card (B6402RegularSystem.Tests (primaryTest p f r) p.s (missed p f r) p.J
        (T+p.s*H)):ℤ))]
    calc
      _=∑ i∈R₀,regularDebt p q H (pointClass f i) := Finset.sum_congr rfl rFee
      _=_ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => rZero i hi)
  have exLe : (Fintype.card (ExceptionalRows E p.s (p.J+p.s) T H (fun e => missed p f e.val)):ℤ)-
      Fintype.card (ExceptionalColumns E p.s (p.J+p.s) T H (fun e => missed p f e.val) (fun e => tailDegree f e.val)) ≤
        ∑ i,tailDebt p q H (pointClass f i) := by
    simp only [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
      ←Finset.sum_sub_distrib]
    calc
      _≤∑ i : E,tailDebt p q H (pointClass f i.val) := by
        apply Finset.sum_le_sum
        intro i _
        apply (tail_bill_bound p.s (p.J+p.s) T H _ _ hT
          ((show tailDegree f i.val≤4 by unfold tailDegree; split_ifs <;> decide).trans Jroom)).trans
        rw [eFee i.val i.property]
      _ = ∑ i∈E₀,tailDebt p q H (pointClass f i) :=
        Finset.sum_coe_sort E₀ (fun i : I => tailDebt p q H (pointClass f i))
      _=_ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => eZero i hi)
  have pEq : ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
      (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
      ∑ i,primaryDebt p q H (pointClass f i) := by
    rw [cast_sum_sub]
    exact Finset.sum_congr rfl (fun i _ => pFee i)
  dsimp only
  dsimp only [T] at pEq regEq exLe
  rw [pEq,regEq]
  unfold classDebt
  rw [←sum_class f (fun c => primaryDebt p q H c+regularDebt p q H c+tailDebt p q H c)]
  simp only [Finset.sum_add_distrib]
  linarith only [exLe]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

end Merged_ZeroMiddleHybridDebt6407
end UnitOfZeroMiddleHybridDebt6407
