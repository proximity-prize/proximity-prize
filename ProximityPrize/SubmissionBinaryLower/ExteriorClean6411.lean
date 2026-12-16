import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open B6402LocatorDivision B6402LocatorOrder P64Caps.Weighted P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)
local notation (priority := high) "X" => Polynomial.X

noncomputable def spatialEmbed6411 : K[X] →+* Tri := C.comp (Polynomial.mapRingHom C)

theorem spatialEmbed_ne6411 {p : K[X]} (hn : p≠0) : spatialEmbed6411 p≠0 :=
  C_ne_zero.mpr ((Polynomial.map_ne_zero_iff C_injective).mpr hn)

theorem spatialEmbed_weight6411 (p : K[X]) (hn : p≠0) (w : ℕ) :
    weightedSupportDegree (spatialEmbed6411 p) w = p.natDegree := by
  rw [show spatialEmbed6411 p = C (p.map C) from rfl,weight_C]
  · exact natDegree_map_eq_of_injective C_injective p
  · exact (Polynomial.map_ne_zero_iff C_injective).mpr hn

theorem spatialEmbed_specialize6411 (p : K[X]) (z : K) (P : K[X]) :
    BCHKSSubstitutionVanish.triEval (spatialEmbed6411 p) z P = p := by
  rw [←P64Cofactor.triEvalHom_apply]
  have h : (evalRingHom z).comp C = RingHom.id K := by ext c; simp
  simp [spatialEmbed6411,P64Cofactor.triEvalHom,Polynomial.map_map,h]

theorem spatialEmbed_line6411 (p : K[X]) {a : K} (away : p.eval a≠0) (y : K[X]) :
    lineOrd (spatialEmbed6411 p) a y=0 := by
  have ev : evalXAt (spatialEmbed6411 p) a = C (C (p.eval a)) := by
    simp [evalXAt,spatialEmbed6411,eval_map,eval₂_at_apply]
  have ne : evalXAt (spatialEmbed6411 p) a≠0 := by rw [ev]; simpa using away
  exact Nat.eq_zero_of_le_zero ((lineOrd_le_natDegree a y ne).trans_eq (natDegree_C _))

theorem coprime_external6411 (p : K[X]) (a : K) (away : p.eval a≠0) :
    IsCoprime ((X : K[X])-C a) p := by
  apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
  exact fun h => away (dvd_iff_isRoot.mp h)

theorem exterior_clean6411 (p : K[X]) (pn : p≠0) (x : I↪K) (S : Finset I)
    (b n w cap seed : ℕ) (away : ∀ i,p.eval (x i)≠0) (Q : Tri) (qn : Q≠0)
    (qreg : locator x S b ∣ Q) (qext : spatialEmbed6411 (p^n) ∣ Q)
    (qw : weightedSupportDegree Q w ≤ cap + n*p.natDegree)
    (qz : ∀ j a,((Q.coeff j).coeff a).natDegree≤seed) :
    ∃ U : Tri, U≠0 ∧ Q = locator x S b * spatialEmbed6411 (p^n) * U ∧
      U.natDegree ≤ Q.natDegree ∧ weightedSupportDegree U w+2*b*S.card≤cap ∧
      (∀ j a,((U.coeff j).coeff a).natDegree≤seed) ∧
      (∀ i (y : K[X]),lineOrd Q (x i) y≤(if i∈S then 2*b else 0)+lineOrd U (x i) y) ∧
      ∀ (z : K) (P : K[X]), BCHKSSubstitutionVanish.triEval Q z P=0 → BCHKSSubstitutionVanish.triEval U z P=0 := by
  classical
  have co : IsCoprime (locator x S b) (spatialEmbed6411 (p^n)) := by
    apply IsCoprime.prod_left
    intro i hi
    have h := ((coprime_external6411 p (x i) (away i)).pow (m:=2*b) (n:=n)).map spatialEmbed6411
    simpa [spatialEmbed6411,fibre] using h
  obtain ⟨U,eq⟩ := co.mul_dvd qreg qext
  have un : U≠0 := fun h => qn (by rw [eq,h,mul_zero])
  have en := spatialEmbed_ne6411 (pow_ne_zero n pn)
  have ln := loc_ne x S b
  have both := mul_ne_zero ln en
  refine ⟨U,un,eq,?_,?_,quotient_seed Q _ U qn eq _ qz,?_,?_⟩
  · rw [eq,natDegree_mul both un]; omega
  · rw [eq,weightedSupportDegree_mul _ _ _ both un,weightedSupportDegree_mul _ _ _ ln en,
      weighted_locator,spatialEmbed_weight6411 _ (pow_ne_zero n pn),natDegree_pow] at qw
    omega
  · intro i y
    rw [eq,lineOrd_mul both un,lineOrd_mul ln en,spatialEmbed_line6411 (p^n) (by simpa using pow_ne_zero n (away i)) y,add_zero]
    exact Nat.add_le_add_right (ord_le x S b i y) _
  · intro z P root
    rw [eq,P64Cofactor.triEval_mul,P64Cofactor.triEval_mul,spatialEmbed_specialize6411] at root
    exact (mul_eq_zero.mp root).resolve_left (mul_ne_zero (curve_ne x S b z P) (pow_ne_zero n pn))

theorem zero_of_orders_exterior6411 [Fintype I] (x : I↪K) (p Q : K[X]) (pn : p≠0)
    (away : ∀ i,p.eval (x i)≠0) (n : ℕ) (m : I→ℕ)
    (old : ∀ i,(X-C (x i))^(m i)∣Q) (extra : p^n∣Q)
    (budget : Q.natDegree < (∑ i,m i) + n*p.natDegree) : Q=0 := by
  classical
  obtain ⟨U,eq⟩ := extra
  by_contra qn
  have un : U≠0 := fun h => qn (by rw [eq,h,mul_zero])
  have each (i : I) : (X-C (x i))^(m i)∣U := by
    have h := (coprime_external6411 p (x i) (away i)).pow (m:=m i) (n:=n)
    apply h.dvd_of_dvd_mul_left
    exact eq ▸ old i
  rw [eq,natDegree_mul (pow_ne_zero n pn) un,natDegree_pow] at budget
  exact un (B6407MixedRegular.zero_of_root_orders x U m each (by omega))

#print axioms exterior_clean6411
#print axioms zero_of_orders_exterior6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
