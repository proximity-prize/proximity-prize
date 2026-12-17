import ProximityPrize.SubmissionLower.Pole110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)
open K1_14_1_4 (centerBase doubleMap)
open KoalaRect (rectComplete rectEvaluated seedSupport)

open Research6966.SourceW110 (weight bounded_iff weight_product)
open Lower6960.PrefixRows (Common)

theorem minimum {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {s : Shape} {word : I → L} {W : ℕ} {U : Fin 2 → ℕ}
    (mem : ∃ J ∈ rectEvaluated Crt word s W U, J ≠ 0) :
    ∃ R ∈ rectComplete Crt word s W U, R ≠ 0 ∧
       ∀ R' ∈ rectComplete Crt word s W U, R' ≠ 0 → R.natDegree ≤ R'.natDegree := by
  classical
  let Has (n : ℕ) := ∃ R ∈ rectComplete Crt word s W U, R ≠ 0 ∧ R.natDegree = n
  have one : ∃ n,Has n := by
    by_contra hb
    have z : rectEvaluated Crt word s W U ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨R,rm,rfl⟩
      have eq : R=0 := by
        by_contra nz
        exact hb ⟨R.natDegree,R,rm,nz,rfl⟩
      simp [eq]
    obtain ⟨J,jm,jn⟩ := mem
    exact jn (by simpa using z jm)
  obtain ⟨R,rm,rn,eq⟩ := Nat.find_spec one
  exact ⟨R,rm,rn,fun R' m n => eq.trans_le (Nat.find_min' one ⟨R',m,n,rfl⟩)⟩

theorem cheaper {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {s : Shape} {word : I → L} {W : ℕ} {U : Fin 2 → ℕ}
    {P Q : Source} (mem : P*Q ∈ rectComplete Crt word s W U)
    (pn : P ≠ 0) (qn : Q ≠ 0) (pp : 0 < P.natDegree)
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (pol : (jetConstant ((rawBlock D)^(s.B+s.J)) : RawSource) ∣
        (jetConstant ((rawBlock D)^(2*P.natDegree)) : RawSource) * forward Crt Q)
    (lim : ((P.coeff P.natDegree).coeff 0).natDegree + 4*h*P.natDegree ≤
         (131070+h) * P.natDegree) :
    ∃ R ∈ rectComplete Crt word s W U, R ≠ 0 ∧ R.natDegree < (P*Q).natDegree := by
  obtain ⟨u,hn⟩ := chooseSeed pn bd
  let p := ((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u)
  let A := replacement D p P.natDegree
  let repJ : Source := jetConstant (phys A)
  have an : A ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ (pole_ne D))
  have zn : repJ ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr (scalar_ne an))
  refine ⟨repJ*Q,?_,mul_ne_zero zn qn,?_⟩
  · have sh := compact_mono A (compact_div pn qn (compact_of_mem mem))
    have cap := weight_mem mem.1.1.1
    rw [weight_product _ _ pn qn] at cap
    have wt : weight (k:=SeedPoly) (131071+h) (131070+h) (repJ*Q) ≤ budget h s W := by
      rw [weight_product _ _ zn qn]
      exact le_trans (Nat.add_le_add_right (replace_degree D pn bd u lim) _) cap
    obtain ⟨am,se⟩ := mem_weight sh wt
    refine ⟨⟨⟨am,?_⟩,replace_pole Crt s p P.natDegree pol⟩,se⟩
    change jetConstant (phys (p^2*(poleProduct D)^(2*P.natDegree)))*Q ∈ physical word s
    rw [map_mul,map_pow,map_pow]
    exact keep_physical s word bd mem.1.1.2 u _
  · rw [natDegree_mul zn qn,natDegree_mul pn qn]
    have zd : repJ.natDegree = 0 := by simp [repJ,jetConstant]
    omega

end
end Oct86.Physical110

